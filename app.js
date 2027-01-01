// Sistem Durumları
const MASTER_KEY = "@Fruwruci9";
const myPeerId = (() => {
  let saved = sessionStorage.getItem('afet_my_peer_id');
  if (!saved) {
    saved = 'p_' + Math.random().toString(36).slice(2, 10) + Date.now().toString(36).slice(-4);
    sessionStorage.setItem('afet_my_peer_id', saved);
  }
  return saved;
})();
let isInstructor = false;
let isInstructorSessionAuthenticated = false; // Bu şifreyi girene daha hiçbir yerde şifre sorulmaz
let activeClassCode = ""; // Tek seferlik oluşturulan aktif ders şifresi
let isClassCodeCreated = false;
let hasJoinedMeeting = false;
let isMicOn = false;
let isCamOn = false;
let isScreenSharing = false;
let localSpeakingActive = false;
let pendingDeviceToActivate = null;
let isHandRaised = false;
let isKvkkActive = false;
let jitsiApi = null; // Eski referans uyumluluğu
let currentMainView = 'video';
let unreadChatCount = 0;
let modalActionCallback = null;
let currentUserName = "Katılımcı";
let spotlightPeerId = null;

// Canlı Oda & WebRTC Durumları
const MQTT_BROKER_URLS = [
  'wss://broker.hivemq.com:8884/mqtt',
  'wss://broker.emqx.io:8084/mqtt'
];
const RTC_CONFIGURATION = {
  iceServers: [
    { urls: 'stun:stun.l.google.com:19302' },
    { urls: 'stun:stun1.l.google.com:19302' },
    { urls: 'stun:stun2.l.google.com:19302' },
    { urls: 'stun:stun.cloudflare.com:3478' }
  ],
  iceCandidatePoolSize: 4
};
let mqttClients = [];
let localBroadcastChannel = null;
let connectedRoomKey = "";
let isRoomBusConnected = false;
let heartbeatTimer = null;
let snapshotFallbackTimer = null;
let rtcStatsMonitorTimer = null;
const seenSyncMsgIds = new Set();
const roomPeers = new Map(); // peerId -> peer profile
const peerRtcMap = new Map(); // peerId -> WebRTC & RTP stats state
const remoteVideoStreams = new Map(); // peerId -> MediaStream
const remoteAudioStreams = new Map(); // peerId -> MediaStream
const peerRelayAudioState = new Map(); // peerId -> { nextPlayTime, lastChunkAt }
let relayAudioScriptNode = null;
let relayAudioSilentGain = null;
let relayAudioSeq = 0;

// G.711 8kHz μ-Law Evrensel Ses Kodek Tablosu (iOS, Android ve Masaüstü %100 Uyumlu)
const MULAW_DECODE_TABLE = (() => {
  const tbl = new Float32Array(256);
  for (let i = 0; i < 256; i++) {
    const mu = (~i) & 0xff;
    const sign = (mu & 0x80) ? -1 : 1;
    const exponent = (mu >> 4) & 0x07;
    const mantissa = mu & 0x0f;
    const sample = (((mantissa << 3) + 0x84) << exponent) - 0x84;
    tbl[i] = (sign * sample) / 32768.0;
  }
  return tbl;
})();

function encodeMuLawSample(floatSample) {
  let s = Math.max(-1, Math.min(1, floatSample));
  let pcm = Math.round(s * 32767);
  let mask = 0xff;
  if (pcm < 0) {
    pcm = -pcm;
    mask = 0x7f;
  }
  if (pcm > 32635) pcm = 32635;
  pcm += 0x84;
  let exponent = 7;
  for (let expMask = 0x4000; (pcm & expMask) === 0 && exponent > 0; exponent--, expMask >>= 1) {}
  const mantissa = (pcm >> (exponent + 3)) & 0x0f;
  const mulaw = (exponent << 4) | mantissa;
  return (~mulaw) & mask & 0xff;
}
let localScreenStream = null;
let activeSyncedDocState = null;
let docDrawHistory = [];
let incomingImageChunks = new Map();
let activeQuizLiveStatus = 'idle'; // 'idle' | 'question' | 'finished'

// EKRAN KAYDI VE YAKALAMA ENGELLEME (ÖZEL KAPALI REFERANSLAR)
const _nativeCanvasCaptureStream = (typeof HTMLCanvasElement !== 'undefined' && typeof HTMLCanvasElement.prototype.captureStream === 'function')
  ? HTMLCanvasElement.prototype.captureStream
  : ((typeof HTMLCanvasElement !== 'undefined' && typeof HTMLCanvasElement.prototype.mozCaptureStream === 'function')
      ? HTMLCanvasElement.prototype.mozCaptureStream
      : null);
const _nativeGetDisplayMedia = (typeof navigator !== 'undefined' && navigator.mediaDevices && typeof navigator.mediaDevices.getDisplayMedia === 'function')
  ? navigator.mediaDevices.getDisplayMedia.bind(navigator.mediaDevices)
  : null;
let _authorizedInstructorDisplayShareToken = false;
let antiCaptureLockUntil = 0;
let antiCaptureAutoTimer = null;

function captureInternalVbgCanvasStream(targetCanvas, fps = 24) {
  if (!_nativeCanvasCaptureStream || !targetCanvas || targetCanvas !== vbgOutputCanvas) {
    throw new DOMException('Bu platformda ekran ve görüntü kaydı alınması yasaktır.', 'NotAllowedError');
  }
  return _nativeCanvasCaptureStream.call(targetCanvas, fps);
}

// Belge & Çizim Sahnesi Durumları
let docTool = 'pan';
let docScale = 1.0;
let docPosX = 0;
let docPosY = 0;
let isPanning = false;
let panStartX = 0;
let panStartY = 0;
let isDrawing = false;
let lastX = 0;
let lastY = 0;

// HTML Güvenliği (XSS Önleme Yardımcı Fonksiyonu)
function escapeHtml(str) {
  return String(str ?? '')
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;')
    .replace(/'/g, '&#39;');
}

// CANLI DEĞERLENDİRME TESTİ DURUMLARI
let quizQuestions = [];
let currentQuizIndex = 0;
let userQuizScore = 0;
let userAnswers = {};
let remoteParticipantAnswers = {}; // { participantName: { qIndex: optionKey } }
let isAnswerRevealed = false;
let quizAuthor = "Eğitmen";
let quizDuration = 30; // Varsayılan süre 30s
let quizTimerRemaining = 30;
let quizTimerInterval = null;
let quizAutoAdvanceTimer = null;
let allParticipantStats = [];
let currentStatsPage = 0;
let activeQuizMeta = null; // { quizId, hostPeerId, hostName, startedAt, questionStartedAt }
let backgroundWorkerTicker = null;
let docSyncWatchdogTimer = null;
let silentKeepAliveAudioEl = null;
let silentKeepAliveWavUrl = null;

function isCurrentDocOwner() {
  if (!activeSyncedDocState || !activeSyncedDocState.presenterPeerId) return false;
  return activeSyncedDocState.presenterPeerId === myPeerId;
}

function isAnotherPeerPresenting() {
  if (!activeSyncedDocState || !activeSyncedDocState.presenterPeerId) return false;
  return activeSyncedDocState.presenterPeerId !== myPeerId;
}

function isCurrentQuizOwner() {
  if (activeQuizLiveStatus === 'idle' || !activeQuizMeta || !activeQuizMeta.hostPeerId) return false;
  return activeQuizMeta.hostPeerId === myPeerId;
}

function isAnotherPeerRunningQuiz() {
  if (activeQuizLiveStatus === 'idle' || !activeQuizMeta || !activeQuizMeta.hostPeerId) return false;
  return activeQuizMeta.hostPeerId !== myPeerId;
}

// Varsayılan Örnek Soru Metni
const defaultQuizRawTemplate = `Soru 1: 7.4 büyüklüğünde bir deprem anında 4. kattaki dairenizde oturma odasındasınız ve sarsıntı şiddetli şekilde devam etmektedir.
Soru Kökü: Bu durumda can güvenliğiniz için yapmanız gereken İLK ve EN DOĞRU eylem hangisidir?
A) Hızla balkona koşup yardım istemek
B) Asansöre binerek zemin kata inmeye çalışmak
C) Merdivenlere yönelerek binayı hemen terk etmek
D) Sağlam bir koltuk veya baza yanında ÇÖK-KAPAN-TUTUN pozisyonu almak
E) Pencereleri açarak hava almaya çalışmak
Cevap: D
Açıklama: Deprem anında merdivenler, balkonlar ve asansörler en dayanıksız noktalardır. Sağlam bir nesnenin yanında Çök-Kapan-Tutun hayat üçgeni sağlar.

Soru 2: Yemek yerken bir kişinin aniden ellerini boğazına götürdüğünü, konuşamadığını ve hızla morarmaya başladığını gördünüz.
Soru Kökü: Bu kazazedeye uygulanması gereken hayat kurtarıcı manevra hangisidir?
A) Arkasına geçip göbek ile göğüs kemiği arasına yukarı doğru Heimlich Manevrası uygulamak
B) Hemen sırtına sert şekilde bardakla soğuk su dökmek
C) Hiç dokunmadan yere yatırıp hemen kalp masajına başlamak
D) Parmakla ağzındaki lokmayı körlemesine aramaya çalışmak
E) Kazazedeye zorla su içirmeye çalışmak
Cevap: A
Açıklama: Tam tıkanmada konuşamama ve elleri boyuna götürme refleksiktir. Heimlich manevrası diyafram basıncıyla soluk borusundaki cismi fırlatır.

Soru 3: Bilinci kapalı ve normal solunumu olmayan yetişkin bir kazazedeye temel yaşam desteği (CPR) uygulanacaktır.
Soru Kökü: Yetişkinlerde kalp masajı ritmi ve döngüsü nasıl olmalıdır?
A) Dakikada 60 bası ritminde, 15 Masaj + 1 Solunum
B) Dakikada 100-120 bası ritminde, 30 Kalp Masajı + 2 Suni Solunum
C) Sadece suni solunum, kalp masajı yapılmaz
D) Dakikada 150 bası ritminde, 50 Masaj + 5 Solunum
E) Dakikada 80 bası ritminde, 10 Masaj + 2 Solunum
Cevap: B
Açıklama: Yetişkin CPR protokolünde dakikada 100-120 bası temposunda göğüs kafesi 5 cm çökecek şekilde 30 Kalp Masajı ve 2 Suni Solunum uygulanır.`;

// Banner'da Yayınlanan Resmi KVKK Metni
const kvkkOfficialText = `⚖️ KVKK & GİZLİLİK BİLGİLENDİRMESİ ⚖️\n\n6698 sayılı Kişisel Verilerin Korunması Kanunu kapsamında bu canlı eğitim oturumunda kişisel verilerin ve eğitim içeriğinin gizliliği esastır.\n\nTelefon veya bilgisayardan ekran kaydı alınması, ekran görüntüsü yakalanması ve izinsiz paylaşılması kesinlikle yasaktır.`;

// 1. PORTAL ROLÜ & GİRİŞ EKRANI KONTROLÜ
function getPortalRole() {
  return window.PORTAL_ROLE === 'instructor' ? 'instructor' : 'participant';
}

function getParticipantInviteUrl(code) {
  const baseUrl = window.location.href.split('#')[0].split('?')[0];
  const participantUrl = /egitmen\.html$/i.test(baseUrl)
    ? baseUrl.replace(/egitmen\.html$/i, 'index.html')
    : baseUrl;
  const cleanCode = String(code || '').trim().toUpperCase();
  return cleanCode ? `${participantUrl}#code=${encodeURIComponent(cleanCode)}` : participantUrl;
}

function switchJoinRoleTab(role) {
  if (getPortalRole() !== 'instructor') role = 'participant';
  const pForm = document.getElementById('participantJoinForm');
  const iForm = document.getElementById('instructorJoinForm');
  const pTab = document.getElementById('tabParticipantBtn');
  const iTab = document.getElementById('tabInstructorBtn');
  const subtitle = document.getElementById('joinModalSubtitle');

  if (role === 'instructor') {
    if (pForm) pForm.classList.add('hidden');
    if (iForm) iForm.classList.remove('hidden');
    if (pTab) pTab.className = "flex-1 py-2 px-3 rounded-xl text-xs font-bold transition text-[#75A7CA] hover:text-white flex items-center justify-center gap-1.5";
    if (iTab) iTab.className = "flex-1 py-2 px-3 rounded-xl text-xs font-black transition bg-[#0074C8] text-white shadow-lg flex items-center justify-center gap-1.5";
    if (subtitle) subtitle.innerText = "Aktif canlı yayınlara katılın veya yeni bir eğitim başlatın:";
    const iInput = document.getElementById('instructorFullNameInput');
    if (iInput) iInput.focus();
  } else {
    if (iForm) iForm.classList.add('hidden');
    if (pForm) pForm.classList.remove('hidden');
    if (iTab) iTab.className = "flex-1 py-2 px-3 rounded-xl text-xs font-bold transition text-[#75A7CA] hover:text-white flex items-center justify-center gap-1.5";
    if (pTab) pTab.className = "flex-1 py-2 px-3 rounded-xl text-xs font-black transition bg-[#0074C8] text-white shadow-lg flex items-center justify-center gap-1.5";
    if (subtitle) subtitle.innerText = "Canlı eğitime katılmak için adınızı ve ders şifrenizi giriniz:";
    const nInput = document.getElementById('userFullNameInput');
    if (nInput) nInput.focus();
  }
}

function updateJoinModalState() {
  const codeInput = document.getElementById('userClassCodeInput');
  const codeBadge = document.getElementById('classCodeDetectedBadge');
  const helpText = document.getElementById('classCodeHelpText');
  const iTab = document.getElementById('tabInstructorBtn');
  const instHint = document.getElementById('instructorExistingSessionHint');

  if (activeClassCode) {
    if (codeInput) {
      codeInput.value = activeClassCode;
      codeInput.readOnly = true;
      codeInput.classList.add('bg-slate-900', 'text-emerald-300', 'border-emerald-500/60');
    }
    if (codeBadge) {
      codeBadge.classList.remove('hidden');
      codeBadge.innerText = `Şifre: ${activeClassCode}`;
    }
    if (helpText) {
      helpText.innerText = "Ders şifresi eğitmen tarafından belirlenmiştir.";
      helpText.className = "text-[11px] text-emerald-400 mt-1 font-semibold";
    }
    if (instHint) {
      instHint.classList.remove('hidden');
      instHint.innerText = `Devam eden canlı yayın algılandı (${activeClassCode}). Yukarıdaki listeden 'Gir' diyebilir veya bağlanabilirsiniz.`;
    }
  } else {
    if (codeInput) {
      codeInput.readOnly = false;
      codeInput.classList.remove('bg-slate-900', 'text-emerald-300', 'border-emerald-500/60');
    }
    if (codeBadge) codeBadge.classList.add('hidden');
    if (instHint) instHint.classList.add('hidden');
  }

  if (getPortalRole() === 'instructor') {
    if (iTab) iTab.classList.remove('hidden');
    switchJoinRoleTab('instructor');
    renderActiveSessionsListUI();
  } else {
    switchJoinRoleTab('participant');
  }
}

// 1.1 KATILIMCI GİRİŞİ (AD SOYAD + DERS ŞİFRESİ)
function proceedToMeetingAsParticipant() {
  const nameInput = document.getElementById('userFullNameInput');
  const codeInput = document.getElementById('userClassCodeInput');
  if (!nameInput || !codeInput) return;
  const name = nameInput.value.trim();
  const code = codeInput.value.trim().toUpperCase();

  if (!name) {
    showToast("Lütfen adınızı ve soyadınızı yazınız.");
    nameInput.focus();
    return;
  }

  if (!code) {
    showToast("Lütfen eğitmeninizin verdiği ders şifresini yazınız.");
    codeInput.focus();
    return;
  }

  // Aktif şifreyi tanımla ve oturuma kaydet
  if (!activeClassCode) {
    activeClassCode = code;
    sessionStorage.setItem('afet_active_class_code', activeClassCode);
    window.location.hash = 'code=' + encodeURIComponent(activeClassCode);
  } else if (code !== activeClassCode.toUpperCase()) {
    activeClassCode = code;
    sessionStorage.setItem('afet_active_class_code', activeClassCode);
  }

  currentUserName = name;
  isInstructor = false;
  const chatNameEl = document.getElementById('chatUserName');
  if (chatNameEl) chatNameEl.value = name;
  syncChatHeaderNameChip(name);
  const joinModal = document.getElementById('joinModal');
  if (joinModal) joinModal.classList.add('hidden');
  hideClassCodeBtnPermanently();

  // Katılımcı için eğitmen butonlarını gizle
  const hEndBtn = document.getElementById('headerEndLessonBtn');
  if (hEndBtn) { hEndBtn.classList.add('hidden'); hEndBtn.classList.remove('md:flex'); }
  const vSwitch = document.getElementById('viewSwitcherContainer');
  if (vSwitch) { vSwitch.classList.add('hidden'); vSwitch.classList.remove('md:flex'); }
  const mobSwitch = document.getElementById('mobileInstructorViewBar');
  if (mobSwitch) mobSwitch.classList.add('hidden');

  hasJoinedMeeting = true;
  unlockAudioOnUserGesture();
  updateDocToolbarPermissions();
  connectToLiveRoom();
}

const GLOBAL_SESSION_TOPIC = 'afet-portal-v3/global-active-session';
const ACTIVE_SESSIONS_PREFIX = 'afet-portal-v3/active-sessions/';
const ACTIVE_SESSION_TTL_MS = 180000;
let discoveredGlobalActiveCode = "";
let lastGlobalSessionPublishAt = 0;
const discoveredActiveSessionsMap = new Map();
let activeSessionWatcherClients = [];
let activeSessionBroadcastListener = null;

function isSessionRecordFresh(rec) {
  return Boolean(rec && rec.active && rec.classCode && (Date.now() - (rec.updatedAt || 0) < ACTIVE_SESSION_TTL_MS));
}

function loadActiveSessionsFromStorage() {
  try {
    const rawMap = localStorage.getItem('afet_active_sessions_map');
    if (rawMap) {
      const parsed = JSON.parse(rawMap);
      if (parsed && typeof parsed === 'object') {
        Object.values(parsed).forEach((rec) => {
          if (isSessionRecordFresh(rec)) {
            const key = normalizeRoomCode(rec.classCode);
            if (key) discoveredActiveSessionsMap.set(key, rec);
          }
        });
      }
    }
    const rawGlobal = localStorage.getItem('afet_global_active_session');
    if (rawGlobal) {
      const g = JSON.parse(rawGlobal);
      if (isSessionRecordFresh(g)) {
        const key = normalizeRoomCode(g.classCode);
        if (key && !discoveredActiveSessionsMap.has(key)) {
          discoveredActiveSessionsMap.set(key, g);
        }
      }
    }
  } catch (e) {}
}

function saveActiveSessionsToStorage() {
  try {
    const now = Date.now();
    const out = {};
    discoveredActiveSessionsMap.forEach((rec, key) => {
      if (rec && rec.active && (now - (rec.updatedAt || 0) < ACTIVE_SESSION_TTL_MS)) {
        out[key] = rec;
      } else {
        discoveredActiveSessionsMap.delete(key);
      }
    });
    localStorage.setItem('afet_active_sessions_map', JSON.stringify(out));
  } catch (e) {}
}

function upsertDiscoveredSessionRecord(rec) {
  if (!rec || typeof rec !== 'object') return;
  const rawCode = String(rec.classCode || '').trim().toUpperCase();
  const normKey = normalizeRoomCode(rawCode);
  if (!normKey) return;

  if (!rec.active || (Date.now() - (rec.updatedAt || 0) >= ACTIVE_SESSION_TTL_MS)) {
    discoveredActiveSessionsMap.delete(normKey);
    if (discoveredGlobalActiveCode === rawCode) {
      discoveredGlobalActiveCode = "";
    }
  } else {
    discoveredActiveSessionsMap.set(normKey, {
      active: true,
      classCode: rawCode,
      hostName: rec.hostName || 'Eğitmen',
      participantCount: Math.max(1, Number(rec.participantCount || 1)),
      hasPresentation: Boolean(rec.hasPresentation),
      startedAt: rec.startedAt || rec.updatedAt || Date.now(),
      updatedAt: rec.updatedAt || Date.now()
    });
    if (!discoveredGlobalActiveCode) {
      discoveredGlobalActiveCode = rawCode;
    }
  }
  saveActiveSessionsToStorage();
  if (getPortalRole() === 'instructor') {
    renderActiveSessionsListUI();
  }
}

function getActiveSessionsList() {
  const now = Date.now();
  const list = [];
  discoveredActiveSessionsMap.forEach((rec, key) => {
    if (!rec || !rec.active || (now - (rec.updatedAt || 0) >= ACTIVE_SESSION_TTL_MS)) {
      discoveredActiveSessionsMap.delete(key);
      return;
    }
    list.push(rec);
  });
  return list.sort((a, b) => (b.updatedAt || 0) - (a.updatedAt || 0));
}

function applyDiscoveredActiveSession(code) {
  const clean = String(code || '').trim().toUpperCase();
  if (!clean) return;
  discoveredGlobalActiveCode = clean;
  if (!activeClassCode) {
    activeClassCode = clean;
    isClassCodeCreated = true;
    try {
      sessionStorage.setItem('afet_active_class_code', activeClassCode);
      localStorage.setItem('afet_active_class_code', activeClassCode);
    } catch (e) {}
    const deskDisplay = document.getElementById('deskClassCodeDisplay');
    if (deskDisplay) deskDisplay.innerText = activeClassCode;
    hideClassCodeBtnPermanently();
    updateJoinModalState();
  }
}

function publishGlobalActiveSessionState(isActive, classCode) {
  lastGlobalSessionPublishAt = Date.now();
  const targetCode = String(classCode || activeClassCode || '').trim().toUpperCase();
  const normKey = normalizeRoomCode(targetCode);
  let startedAt = Date.now();
  if (isActive && targetCode) {
    try {
      const savedStart = Number(sessionStorage.getItem('afet_session_started_at_' + normKey));
      if (savedStart > 0) startedAt = savedStart;
      else sessionStorage.setItem('afet_session_started_at_' + normKey, String(startedAt));
    } catch (e) {}
  }

  const record = isActive && targetCode
    ? {
        active: true,
        classCode: targetCode,
        hostName: currentUserName || 'Eğitmen',
        participantCount: Math.max(1, 1 + (roomPeers ? roomPeers.size : 0)),
        hasPresentation: typeof hasActiveLoadedPresentation === 'function' ? hasActiveLoadedPresentation() : false,
        startedAt,
        updatedAt: Date.now()
      }
    : { active: false, classCode: targetCode || null, updatedAt: Date.now() };
  const serialized = JSON.stringify(record);

  if (targetCode) {
    upsertDiscoveredSessionRecord(record);
  }

  const remainingActive = !isActive ? (getActiveSessionsList()[0] || null) : null;
  const globalTopicRecord = isActive ? record : (remainingActive || record);
  const globalTopicSerialized = JSON.stringify(globalTopicRecord);

  try {
    if (isActive && targetCode) {
      localStorage.setItem('afet_active_class_code', record.classCode);
      localStorage.setItem('afet_global_active_session', serialized);
      sessionStorage.setItem('afet_active_class_code', record.classCode);
    } else {
      const storedCode = (localStorage.getItem('afet_active_class_code') || '').trim().toUpperCase();
      if (!targetCode || storedCode === targetCode) {
        if (remainingActive) {
          localStorage.setItem('afet_active_class_code', remainingActive.classCode);
          localStorage.setItem('afet_global_active_session', JSON.stringify(remainingActive));
        } else {
          localStorage.removeItem('afet_active_class_code');
          localStorage.removeItem('afet_global_active_session');
        }
      }
      const ssCode = (sessionStorage.getItem('afet_active_class_code') || '').trim().toUpperCase();
      if (!targetCode || ssCode === targetCode) {
        sessionStorage.removeItem('afet_active_class_code');
      }
    }
  } catch (e) {}

  if (typeof BroadcastChannel !== 'undefined') {
    try {
      const bc = new BroadcastChannel('afet_global_session');
      bc.postMessage(record);
      bc.close();
    } catch (e) {}
  }

  const roomSessionTopic = normKey ? (ACTIVE_SESSIONS_PREFIX + normKey) : null;
  const connectedClients = mqttClients.filter(c => c && c.connected);
  if (connectedClients.length > 0) {
    connectedClients.forEach(c => {
      try {
        c.publish(GLOBAL_SESSION_TOPIC, globalTopicSerialized, { qos: 0, retain: true });
        if (roomSessionTopic) {
          c.publish(roomSessionTopic, serialized, { qos: 0, retain: true });
        }
      } catch (e) {}
    });
  } else if (!isActive && window.mqtt && typeof window.mqtt.connect === 'function') {
    // Yalnızca kapanan bağımsız yayının topic'ini temizle; diğer aktif yayınlar kalsın
    MQTT_BROKER_URLS.forEach((brokerUrl) => {
      try {
        const tmp = window.mqtt.connect(brokerUrl, {
          clientId: `afet_clr_${Math.random().toString(36).slice(2, 8)}`,
          clean: true,
          connectTimeout: 3000,
          reconnectPeriod: 0,
          forceNativeWebSocket: true
        });
        tmp.on('connect', () => {
          try {
            tmp.publish(GLOBAL_SESSION_TOPIC, globalTopicSerialized, { qos: 0, retain: true });
            if (roomSessionTopic) {
              tmp.publish(roomSessionTopic, serialized, { qos: 0, retain: true });
            }
            setTimeout(() => { try { tmp.end(true); } catch (e) {} }, 400);
          } catch (e) {}
        });
        setTimeout(() => { try { tmp.end(true); } catch (e) {} }, 2500);
      } catch (e) {}
    });
  }
}

function readLocalStoredActiveSession() {
  const urlCode = parseUrlCode();
  if (urlCode) return urlCode.toUpperCase();
  try {
    const ss = sessionStorage.getItem('afet_active_class_code');
    if (ss) return ss.toUpperCase();
    const rawGlobal = localStorage.getItem('afet_global_active_session');
    if (rawGlobal) {
      const parsed = JSON.parse(rawGlobal);
      if (parsed && parsed.active && parsed.classCode && (Date.now() - (parsed.updatedAt || 0) < 600000)) {
        return String(parsed.classCode).toUpperCase();
      }
    }
    const ls = localStorage.getItem('afet_active_class_code');
    if (ls) return ls.toUpperCase();
  } catch (e) {}
  return discoveredGlobalActiveCode || null;
}

function probeGlobalActiveSession(timeoutMs = 1300) {
  return new Promise((resolve) => {
    const localFound = readLocalStoredActiveSession();
    if (localFound) {
      resolve(localFound);
      return;
    }
    loadActiveSessionsFromStorage();
    const existingList = getActiveSessionsList();
    if (existingList.length > 0) {
      resolve(existingList[0].classCode);
      return;
    }
    if (!window.mqtt || typeof window.mqtt.connect !== 'function') {
      resolve(null);
      return;
    }

    let settled = false;
    const probeClients = [];
    const finish = (code) => {
      if (settled) return;
      settled = true;
      probeClients.forEach(c => { try { c.end(true); } catch (e) {} });
      resolve(code || null);
    };

    const timer = setTimeout(() => finish(null), timeoutMs);

    MQTT_BROKER_URLS.forEach((brokerUrl) => {
      try {
        const client = window.mqtt.connect(brokerUrl, {
          clientId: `afet_probe_${Math.random().toString(36).slice(2, 8)}`,
          clean: true,
          connectTimeout: 2500,
          reconnectPeriod: 0,
          forceNativeWebSocket: true
        });
        probeClients.push(client);
        client.on('connect', () => {
          client.subscribe(GLOBAL_SESSION_TOPIC, { qos: 0 });
          client.subscribe(`${ACTIVE_SESSIONS_PREFIX}+`, { qos: 0 });
        });
        client.on('message', (topic, buf) => {
          try {
            const raw = typeof buf === 'string' ? buf : new TextDecoder().decode(buf);
            const data = JSON.parse(raw);
            upsertDiscoveredSessionRecord(data);
            if (isSessionRecordFresh(data)) {
              clearTimeout(timer);
              finish(String(data.classCode).toUpperCase());
            }
          } catch (e) {}
        });
        client.on('error', () => {});
      } catch (e) {}
    });
  });
}

function stopActiveSessionsDirectoryWatcher() {
  activeSessionWatcherClients.forEach(c => { try { c.end(true); } catch (e) {} });
  activeSessionWatcherClients = [];
  if (activeSessionBroadcastListener) {
    try { activeSessionBroadcastListener.close(); } catch (e) {}
    activeSessionBroadcastListener = null;
  }
}

function startActiveSessionsDirectoryWatcher() {
  if (getPortalRole() !== 'instructor' || hasJoinedMeeting) return;
  loadActiveSessionsFromStorage();
  renderActiveSessionsListUI();

  const statusEl = document.getElementById('activeSessionsStatusText');
  if (statusEl) statusEl.innerText = "Canlı yayınlar taranıyor...";

  if (!activeSessionBroadcastListener && typeof BroadcastChannel !== 'undefined') {
    try {
      activeSessionBroadcastListener = new BroadcastChannel('afet_global_session');
      activeSessionBroadcastListener.onmessage = (ev) => {
        if (ev && ev.data) {
          upsertDiscoveredSessionRecord(ev.data);
        }
      };
    } catch (e) {}
  }

  if (activeSessionWatcherClients.length > 0 || !window.mqtt || typeof window.mqtt.connect !== 'function') {
    if (statusEl) statusEl.innerText = "Anlık tarama aktif";
    return;
  }

  MQTT_BROKER_URLS.forEach((brokerUrl) => {
    try {
      const client = window.mqtt.connect(brokerUrl, {
        clientId: `afet_dir_${Math.random().toString(36).slice(2, 8)}`,
        clean: true,
        connectTimeout: 4000,
        reconnectPeriod: 3500,
        forceNativeWebSocket: true
      });
      activeSessionWatcherClients.push(client);
      client.on('connect', () => {
        if (hasJoinedMeeting) {
          stopActiveSessionsDirectoryWatcher();
          return;
        }
        client.subscribe(GLOBAL_SESSION_TOPIC, { qos: 0 });
        client.subscribe(`${ACTIVE_SESSIONS_PREFIX}+`, { qos: 0 });
        const st = document.getElementById('activeSessionsStatusText');
        if (st) st.innerText = "Canlı ağ bağlı";
      });
      client.on('message', (topic, buf) => {
        try {
          const raw = typeof buf === 'string' ? buf : new TextDecoder().decode(buf);
          const data = JSON.parse(raw);
          upsertDiscoveredSessionRecord(data);
        } catch (e) {}
      });
      client.on('error', () => {});
    } catch (e) {}
  });
}

function refreshActiveSessionsDirectory() {
  loadActiveSessionsFromStorage();
  renderActiveSessionsListUI();
  stopActiveSessionsDirectoryWatcher();
  startActiveSessionsDirectoryWatcher();
  showToast("Aktif canlı yayın listesi yenileniyor...");
}

function formatSessionAgeShort(startedAt) {
  const diffSec = Math.max(0, Math.floor((Date.now() - (startedAt || Date.now())) / 1000));
  if (diffSec < 60) return `${diffSec} sn önce başladı`;
  const mins = Math.floor(diffSec / 60);
  if (mins < 60) return `${mins} dk önce başladı`;
  return `${Math.floor(mins / 60)} sa önce başladı`;
}

function renderActiveSessionsListUI() {
  const listEl = document.getElementById('activeSessionsList');
  const panelEl = document.getElementById('activeSessionsPanel');
  const countBadge = document.getElementById('activeSessionsCountBadge');
  if (!listEl) return;

  const sessions = getActiveSessionsList();
  if (countBadge) {
    countBadge.innerText = String(sessions.length);
  }

  if (panelEl) {
    if (sessions.length > 0) {
      panelEl.className = "bg-gradient-to-br from-[#042D5C] via-[#03254A] to-[#02152B] border-2 border-emerald-400/80 rounded-2xl p-3.5 sm:p-4 shadow-2xl shadow-emerald-950/60 transition-all duration-300";
      listEl.className = "space-y-3 max-h-72 overflow-y-auto pr-0.5";
    } else {
      panelEl.className = "bg-[#02152B] border border-[#75A7CA]/35 rounded-2xl p-3 shadow-inner transition-all duration-300";
      listEl.className = "space-y-2 max-h-36 overflow-y-auto pr-0.5";
    }
  }

  if (sessions.length === 0) {
    listEl.innerHTML = `
      <div class="text-center py-3 px-2 text-[11px] text-[#75A7CA]/85">
        <i class="fa-solid fa-tower-broadcast text-base mb-1 block opacity-60"></i>
        <span>Şu an devam eden aktif canlı yayın oturumu bulunamadı.</span>
      </div>
    `;
    return;
  }

  listEl.innerHTML = sessions.map((sess) => {
    const code = escapeHtml(sess.classCode);
    const host = escapeHtml(sess.hostName || 'Eğitmen');
    const pCount = Math.max(1, Number(sess.participantCount || 1));
    const age = formatSessionAgeShort(sess.startedAt || sess.updatedAt);
    const presBadge = sess.hasPresentation
      ? `<span class="bg-amber-500/20 text-amber-200 border border-amber-400/50 px-2 py-0.5 rounded-full text-[10px] font-bold flex items-center gap-1"><i class="fa-solid fa-file-powerpoint text-[9px]"></i> Sunum Açık</span>`
      : '';
    return `
      <div class="bg-[#02152B]/90 border-2 border-emerald-500/55 hover:border-emerald-400 rounded-2xl p-3.5 sm:p-4 flex flex-col sm:flex-row sm:items-center justify-between gap-3 shadow-xl transition">
        <div class="min-w-0 flex-1 text-left space-y-1.5">
          <div class="flex items-center gap-2 flex-wrap">
            <span class="inline-flex items-center gap-1.5 bg-emerald-500/20 border border-emerald-400/50 text-emerald-300 px-2 py-0.5 rounded-full text-[10px] font-black uppercase tracking-wider shrink-0">
              <span class="w-2 h-2 rounded-full bg-emerald-400 animate-ping"></span>
              <span>CANLI YAYIN</span>
            </span>
            <span class="font-mono font-black text-amber-300 text-base sm:text-xl tracking-widest">${code}</span>
          </div>
          <div class="flex items-center gap-2 flex-wrap text-xs text-[#CBE4F5]">
            <span class="font-bold flex items-center gap-1.5"><i class="fa-solid fa-chalkboard-user text-[#75A7CA]"></i>${host}</span>
            <span class="text-[#75A7CA]/50">•</span>
            <span class="bg-emerald-950/90 text-emerald-300 border border-emerald-500/40 px-2 py-0.5 rounded-full text-[10px] font-bold flex items-center gap-1"><i class="fa-solid fa-users text-[9px]"></i>${pCount} Kişi</span>
            ${presBadge}
            <span class="text-[11px] text-[#75A7CA]">${age}</span>
          </div>
        </div>
        <button type="button" onclick="joinExistingSessionAsInstructor('${code}')" class="shrink-0 w-full sm:w-auto bg-gradient-to-r from-emerald-500 to-teal-500 hover:from-emerald-400 hover:to-teal-400 active:scale-95 text-white font-black text-xs sm:text-sm px-5 py-3 rounded-xl shadow-xl shadow-emerald-950/70 flex items-center justify-center gap-2 border border-emerald-300/60 transition">
          <i class="fa-solid fa-right-to-bracket"></i>
          <span>Yayına Gir</span>
        </button>
      </div>
    `;
  }).join('');
}

function joinExistingSessionAsInstructor(targetCode, bypassPasswordPrompt = false) {
  if (getPortalRole() !== 'instructor') return;
  const cleanCode = String(targetCode || '').trim().toUpperCase();
  if (!cleanCode) return;

  const nameInput = document.getElementById('instructorFullNameInput');
  const passInput = document.getElementById('instructorJoinPassInput');
  const name = nameInput ? nameInput.value.trim() : "";
  const pass = passInput ? passInput.value.trim() : "";
  const needsPassword = !bypassPasswordPrompt && !isInstructorSessionAuthenticated && pass !== MASTER_KEY;
  const needsName = !name;

  if (needsName || needsPassword) {
    if (bypassPasswordPrompt && !needsPassword && needsName) {
      showToast("Lütfen Ad Soyad bilginizi giriniz!");
      if (nameInput) nameInput.focus();
      return;
    }
    const promptDesc = needsName && needsPassword
      ? `${cleanCode} kodlu canlı yayına katılmak için adınızı soyadınızı ve moderatör şifresini giriniz:`
      : (needsName
        ? `${cleanCode} kodlu canlı yayına katılmak için adınızı ve soyadınızı giriniz:`
        : `${cleanCode} kodlu yayına katılmak için Moderatör Şifresini giriniz:`);
    openPasswordModal(
      "Aktif Canlı Yayına Gir",
      promptDesc,
      () => {
        joinExistingSessionAsInstructor(cleanCode, true);
      },
      {
        requireName: true,
        initialName: name,
        requirePassword: needsPassword
      }
    );
    return;
  }

  stopActiveSessionsDirectoryWatcher();
  activeClassCode = cleanCode;
  isClassCodeCreated = true;
  discoveredGlobalActiveCode = cleanCode;
  try {
    sessionStorage.setItem('afet_active_class_code', activeClassCode);
    localStorage.setItem('afet_active_class_code', activeClassCode);
    sessionStorage.setItem('afet_instructor_authed', 'true');
  } catch (e) {}

  currentUserName = name;
  const chatNameEl = document.getElementById('chatUserName');
  if (chatNameEl) chatNameEl.value = name;
  syncChatHeaderNameChip(name);
  isInstructorSessionAuthenticated = true;

  const joinModal = document.getElementById('joinModal');
  if (joinModal) joinModal.classList.add('hidden');
  hasJoinedMeeting = true;
  unlockAudioOnUserGesture();
  enterInstructorMode();

  window.location.hash = 'code=' + encodeURIComponent(activeClassCode);
  const deskDisplay = document.getElementById('deskClassCodeDisplay');
  if (deskDisplay) deskDisplay.innerText = activeClassCode;
  hideClassCodeBtnPermanently();
  showToast(`Aktif canlı yayına bağlanılıyor: ${activeClassCode}`);
  connectToLiveRoom();
}

function closeNewSessionConfirmModal() {
  const m = document.getElementById('newSessionConfirmModal');
  if (m) m.classList.add('hidden');
}

function confirmJoinExistingFromDialog() {
  closeNewSessionConfirmModal();
  const list = getActiveSessionsList();
  if (list.length > 0) {
    joinExistingSessionAsInstructor(list[0].classCode);
  } else {
    proceedToMeetingAsInstructor(false, true);
  }
}

function confirmStartIndependentNewSession() {
  closeNewSessionConfirmModal();
  proceedToMeetingAsInstructor(true, true);
}

// 1.2 EĞİTMEN / MODERATÖR GİRİŞİ (MASTER KEY: @Fruwruci9)
async function proceedToMeetingAsInstructor(forceCreateNew = false, skipConfirmDialog = false) {
  if (getPortalRole() !== 'instructor') return;
  const nameInput = document.getElementById('instructorFullNameInput');
  const passInput = document.getElementById('instructorJoinPassInput');
  const name = nameInput ? nameInput.value.trim() : "";
  const pass = passInput ? passInput.value.trim() : "";

  if (!name) {
    showToast("Lütfen Ad Soyad bilginizi giriniz!");
    if (nameInput) nameInput.focus();
    return;
  }

  if (!isInstructorSessionAuthenticated && pass !== MASTER_KEY) {
    showToast("Hatalı eğitmen / moderatör şifresi!");
    if (passInput) {
      passInput.value = "";
      passInput.focus();
    }
    return;
  }

  const knownActiveList = getActiveSessionsList();
  if (forceCreateNew && !skipConfirmDialog && knownActiveList.length > 0) {
    const descEl = document.getElementById('newSessionConfirmDesc');
    const joinBtnLbl = document.getElementById('newSessionJoinExistingLabel');
    const primaryCode = knownActiveList[0].classCode;
    if (descEl) {
      descEl.innerText = `Şu anda "${primaryCode}" dahil ${knownActiveList.length} aktif canlı yayın devam ediyor. Mevcut yayına mı girmek istersiniz, yoksa eski yayını kapatmadan tamamen bağımsız ayrı bir yayın odası mı açmak istersiniz?`;
    }
    if (joinBtnLbl) {
      joinBtnLbl.innerText = `Mevcut Yayına Gir (${primaryCode})`;
    }
    const modal = document.getElementById('newSessionConfirmModal');
    if (modal) {
      modal.classList.remove('hidden');
      return;
    }
  }

  if (forceCreateNew) {
    activeClassCode = "";
    isClassCodeCreated = false;
  } else if (!activeClassCode) {
    // Halihazırda devam eden bir canlı yayın varsa yenisini açmadan doğrudan var olana bağlan
    if (knownActiveList.length > 0) {
      activeClassCode = knownActiveList[0].classCode;
    } else {
      showToast("Aktif canlı yayın kontrol ediliyor...");
      const existingCode = await probeGlobalActiveSession(1300);
      if (existingCode) {
        activeClassCode = existingCode;
      }
    }
  }

  stopActiveSessionsDirectoryWatcher();
  currentUserName = name;
  const chatNameEl = document.getElementById('chatUserName');
  if (chatNameEl) chatNameEl.value = name;
  syncChatHeaderNameChip(name);
  isInstructorSessionAuthenticated = true; // Bu oturumda bir daha asla şifre sorulmaz!
  sessionStorage.setItem('afet_instructor_authed', 'true');
  const joinModal = document.getElementById('joinModal');
  if (joinModal) joinModal.classList.add('hidden');
  hasJoinedMeeting = true;
  unlockAudioOnUserGesture();
  enterInstructorMode();

  if (!activeClassCode) {
    // Aktif yayın yoksa (veya bilinçli olarak bağımsız yeni yayın açıldıysa) yeni benzersiz şifre ekranı açılır
    openClassCodeSetupModal();
  } else {
    isClassCodeCreated = true;
    window.location.hash = 'code=' + encodeURIComponent(activeClassCode);
    const deskDisplay = document.getElementById('deskClassCodeDisplay');
    if (deskDisplay) deskDisplay.innerText = activeClassCode;
    hideClassCodeBtnPermanently();
    showToast(`Devam eden canlı yayına bağlanılıyor: ${activeClassCode}`);
    connectToLiveRoom();
  }
}

// 2. DERS ŞİFRESİ OLUŞTURMA İŞLEMLERİ (ÖZEL EKRAN, TEK SEFERLİK VE KİLİTLENİR)
function openClassCodeSetupModal() {
  if (getPortalRole() !== 'instructor') return;
  if (isClassCodeCreated && activeClassCode) {
    showToast(`Ders şifresi zaten oluşturuldu ve kilitlendi: ${activeClassCode}`);
    return;
  }

  if (!isInstructorSessionAuthenticated) {
    openPasswordModal("Eğitmen / Moderatör Doğrulaması", "Ders şifresi oluşturmak için yönetici şifresini giriniz:", () => {
      openClassCodeSetupModal();
    });
    return;
  }

  const input = document.getElementById('classCodeGeneratedInput');
  if (input && !input.value) {
    generateRandomClassCode();
  } else {
    updateClassCodeLinkPreview();
  }
  const modal = document.getElementById('classCodeModal');
  if (modal) modal.classList.remove('hidden');
  if (input) input.focus();
}

function closeClassCodeModal() {
  const modal = document.getElementById('classCodeModal');
  if (modal) modal.classList.add('hidden');
  // Eğitmen şifre ekranını onaylamadan kapatırsa odayı şifresiz bırakmamak için üretilen kodu otomatik kilitleyip bağla
  if (hasJoinedMeeting && !activeClassCode && getPortalRole() === 'instructor') {
    const input = document.getElementById('classCodeGeneratedInput');
    if (input && !input.value.trim()) generateRandomClassCode();
    confirmAndLockClassCode();
  }
}

function generateRandomClassCode() {
  let code = '';
  for (let attempt = 0; attempt < 15; attempt++) {
    const randNum = Math.floor(1000 + Math.random() * 9000);
    const candidate = `AFET-${randNum}`;
    const norm = normalizeRoomCode(candidate);
    if (!discoveredActiveSessionsMap.has(norm)) {
      code = candidate;
      break;
    }
  }
  if (!code) code = `AFET-${Math.floor(1000 + Math.random() * 9000)}`;
  const input = document.getElementById('classCodeGeneratedInput');
  if (input) input.value = code;
  updateClassCodeLinkPreview();
}

function updateClassCodeLinkPreview() {
  const input = document.getElementById('classCodeGeneratedInput');
  const preview = document.getElementById('classCodeLinkPreview');
  const code = (input && input.value.trim()) ? input.value.trim().toUpperCase() : 'AFET-XXXX';
  if (preview) {
    preview.innerText = getParticipantInviteUrl(code);
  }
}

function confirmAndLockClassCode() {
  if (getPortalRole() !== 'instructor') return;
  const input = document.getElementById('classCodeGeneratedInput');
  if (!input) return;
  const code = input.value.trim().toUpperCase();
  if (!code || code.length < 3) {
    showToast("Lütfen geçerli bir ders şifresi belirleyiniz.");
    input.focus();
    return;
  }

  activeClassCode = code;
  isClassCodeCreated = true;
  sessionStorage.setItem('afet_active_class_code', activeClassCode);
  localStorage.setItem('afet_active_class_code', activeClassCode);
  window.location.hash = 'code=' + encodeURIComponent(activeClassCode);
  publishGlobalActiveSessionState(true, activeClassCode);

  updateJoinModalState();

  const deskDisplay = document.getElementById('deskClassCodeDisplay');
  if (deskDisplay) deskDisplay.innerText = activeClassCode;

  const userInput = document.getElementById('userClassCodeInput');
  if (userInput) userInput.value = "";

  hideClassCodeBtnPermanently();

  const waBtn = document.getElementById('whatsappShareBtn');
  if (waBtn) {
    waBtn.classList.add('ring-2', 'ring-emerald-300', 'animate-pulse');
    setTimeout(() => waBtn.classList.remove('animate-pulse'), 4000);
  }

  const ccModal = document.getElementById('classCodeModal');
  if (ccModal) ccModal.classList.add('hidden');
  showToast(`Ders şifresi "${activeClassCode}" olarak kilitlendi. WhatsApp ile paylaşabilirsiniz!`);

  if (hasJoinedMeeting) {
    connectToLiveRoom();
  }
}

function hideClassCodeBtnPermanently() {
  const btn = document.getElementById('getClassCodeBtn');
  if (btn) btn.style.display = 'none';
}

function copyClassCodeToClipboard() {
  if (!activeClassCode) {
    showToast("Henüz bir ders şifresi oluşturulmadı.");
    return;
  }
  navigator.clipboard.writeText(activeClassCode).then(() => {
    showToast(`Ders şifresi kopyalandı: ${activeClassCode}`);
  }).catch(() => {
    showToast(`Ders şifresi: ${activeClassCode}`);
  });
}

// 2.1 ODA İSMİNİ DERS ŞİFRESİNE GÖRE BELİRLE (TÜRKÇE KARAKTER VE TİRE NORMALİZASYONLU)
function normalizeRoomCode(str) {
  return String(str || '')
    .trim()
    .replace(/ğ/gi, 'g').replace(/ü/gi, 'u').replace(/ş/gi, 's')
    .replace(/ı/g, 'i').replace(/İ/g, 'I').replace(/ö/gi, 'o').replace(/ç/gi, 'c')
    .replace(/[^a-zA-Z0-9]/g, '')
    .toUpperCase();
}

function getRoomName() {
  if (activeClassCode) {
    const clean = normalizeRoomCode(activeClassCode);
    return "AFET_" + (clean || "GENEL");
  }
  const hash = window.location.hash.replace('#', '').trim();
  if (hash && !hash.startsWith('code=')) {
    const cleanHash = normalizeRoomCode(hash);
    if (cleanHash) return "AFET_" + cleanHash;
  }
  return "AFET_GENELODA";
}

function getMyPeerProfile() {
  return {
    peerId: myPeerId,
    name: currentUserName || "Katılımcı",
    isInstructor: Boolean(isInstructor),
    isMicOn: Boolean(isMicOn),
    isCamOn: Boolean(isCamOn),
    isScreenSharing: Boolean(isScreenSharing),
    isHandRaised: Boolean(isHandRaised),
    isSpeaking: Boolean(localSpeakingActive && isMicOn),
    virtualBg: currentVirtualBg || 'original',
    activeDoc: (isCurrentDocOwner() && activeSyncedDocState)
      ? {
          docId: activeSyncedDocState.docId || null,
          presenterPeerId: myPeerId,
          presenterName: activeSyncedDocState.presenterName || currentUserName || "Eğitmen",
          lockedAt: Number(activeSyncedDocState.lockedAt) || 0,
          slideIndex: Number(activeSyncedDocState.slideIndex) || 0,
          totalSlides: Array.isArray(activeSyncedDocState.slides) ? activeSyncedDocState.slides.length : 0,
          view: currentMainView
        }
      : null,
    activeQuiz: (isCurrentQuizOwner() && activeQuizMeta)
      ? {
          quizId: activeQuizMeta.quizId,
          hostPeerId: myPeerId,
          hostName: activeQuizMeta.hostName || currentUserName || "Eğitmen",
          startedAt: Number(activeQuizMeta.startedAt) || 0,
          status: activeQuizLiveStatus,
          index: Number(currentQuizIndex) || 0,
          isAnswerRevealed: Boolean(isAnswerRevealed),
          remainingSec: Number(quizTimerRemaining) || 0
        }
      : null
  };
}

function isPeerRtcAlive(pid) {
  const entry = peerRtcMap.get(pid);
  if (!entry || !entry.pc) return false;
  const cs = entry.pc.connectionState;
  const ics = entry.pc.iceConnectionState;
  return cs === 'connected' || cs === 'connecting' || ics === 'connected' || ics === 'completed' || ics === 'checking';
}

function stopBackgroundWorkerTicker() {
  if (backgroundWorkerTicker) {
    try { backgroundWorkerTicker.terminate(); } catch (e) {}
    backgroundWorkerTicker = null;
  }
}

function startBackgroundWorkerTicker(onTickCallback, intervalMs = 4200) {
  stopBackgroundWorkerTicker();
  if (typeof Worker !== 'undefined' && typeof Blob !== 'undefined' && typeof URL !== 'undefined') {
    try {
      const workerCode = `setInterval(function(){ postMessage('tick'); }, ${Number(intervalMs) || 4200});`;
      const blob = new Blob([workerCode], { type: 'application/javascript' });
      const workerUrl = URL.createObjectURL(blob);
      backgroundWorkerTicker = new Worker(workerUrl);
      backgroundWorkerTicker.onmessage = () => {
        try { onTickCallback(); } catch (e) {}
      };
      setTimeout(() => { try { URL.revokeObjectURL(workerUrl); } catch (e) {} }, 3000);
      return;
    } catch (e) {
      backgroundWorkerTicker = null;
    }
  }
}

// 3. GERÇEK ZAMANLI ÇOKLU SUNUCU SENKRONİZASYON & WEBRTC MOTORU (SIFIR GİRİŞ ENGELİ)
function initJitsi() {
  connectToLiveRoom();
}

function disconnectFromLiveRoom(sendLeaveNotice = true) {
  if (sendLeaveNotice && isRoomBusConnected) {
    try {
      publishRoomBroadcast({ action: 'PRESENCE_LEAVE', peerId: myPeerId, explicit: true }, 1);
    } catch (e) {}
  }
  stopBackgroundWorkerTicker();
  if (heartbeatTimer) {
    clearInterval(heartbeatTimer);
    heartbeatTimer = null;
  }
  if (docSyncWatchdogTimer) {
    clearInterval(docSyncWatchdogTimer);
    docSyncWatchdogTimer = null;
  }
  if (snapshotFallbackTimer) {
    clearInterval(snapshotFallbackTimer);
    snapshotFallbackTimer = null;
  }
  if (rtcStatsMonitorTimer) {
    clearInterval(rtcStatsMonitorTimer);
    rtcStatsMonitorTimer = null;
  }
  if (silentKeepAliveAudioEl) {
    try { silentKeepAliveAudioEl.pause(); silentKeepAliveAudioEl.remove(); } catch (e) {}
    silentKeepAliveAudioEl = null;
  }
  peerRelayAudioState.clear();
  if (localBroadcastChannel) {
    try { localBroadcastChannel.close(); } catch (e) {}
    localBroadcastChannel = null;
  }
  mqttClients.forEach(client => {
    try { client.end(true); } catch (e) {}
  });
  mqttClients = [];
  isRoomBusConnected = false;

  // Tüm WebRTC bağlantılarını temizle
  peerRtcMap.forEach((entry, pid) => closePeerConnection(pid));
  peerRtcMap.clear();
  roomPeers.clear();
  remoteVideoStreams.clear();
  remoteAudioStreams.clear();
  const audioContainer = document.getElementById('remoteAudioContainer');
  if (audioContainer) audioContainer.innerHTML = '';
}

function connectToLiveRoom() {
  const roomKey = getRoomName();
  if (connectedRoomKey === roomKey && (mqttClients.length > 0 || localBroadcastChannel)) {
    // Zaten aynı odadayız, sadece güncel profilimizi duyur
    publishRoomBroadcast({ action: 'PRESENCE_JOIN', peer: getMyPeerProfile() });
    renderClassroomPresenceUI();
    return;
  }

  if (connectedRoomKey && connectedRoomKey !== roomKey) {
    disconnectFromLiveRoom(true);
  }
  connectedRoomKey = roomKey;

  const loader = document.getElementById('loadingOverlay');
  if (loader) loader.classList.remove('hidden');

  renderClassroomPresenceUI();

  const topicBase = `afet-portal-v3/${roomKey}`;
  const broadcastTopic = `${topicBase}/broadcast`;
  const myDirectTopic = `${topicBase}/peer/${myPeerId}`;
  const docStateTopic = `${topicBase}/doc-state`;

  // 1. Aynı tarayıcıdaki sekmeler arası 0ms senkronizasyon kanalı
  if (typeof BroadcastChannel !== 'undefined') {
    try {
      localBroadcastChannel = new BroadcastChannel(`afet_bc_${roomKey}`);
      localBroadcastChannel.onmessage = (ev) => {
        if (!ev || !ev.data) return;
        const env = ev.data;
        if (env.targetPeerId && env.targetPeerId !== myPeerId) return;
        processIncomingEnvelope(env);
      };
    } catch (e) {}
  }

  // 2. Küresel bulut MQTT over WSS çift yedekli bağlantı (Farklı telefonlar, 4G ve Wi-Fi ağları için)
  const markConnectedOnce = () => {
    if (!isRoomBusConnected) {
      isRoomBusConnected = true;
      if (loader) loader.classList.add('hidden');
      const dot = document.getElementById('syncStatusDot');
      if (dot) dot.className = "w-2.5 h-2.5 rounded-full bg-emerald-400 shrink-0";
      showToast(`Canlı sınıfa bağlandınız (${activeClassCode || 'Genel Oda'}).`);
      // Paylaşılan bağlantıyla veya mevcut oturuma katılanlar (eğitmenler dahil) için aktif sunum/test durumunu iste
      setTimeout(() => {
        if (hasJoinedMeeting && !isCurrentDocOwner() && !isCurrentQuizOwner()) {
          publishRoomBroadcast({ action: 'REQUEST_ROOM_STATE', peer: getMyPeerProfile() }, 1);
        }
      }, 900);
      setTimeout(() => {
        if (hasJoinedMeeting && !activeSyncedDocState && activeQuizLiveStatus === 'idle') {
          publishRoomBroadcast({ action: 'REQUEST_ROOM_STATE', peer: getMyPeerProfile() }, 1);
        }
      }, 2600);
      if (isInstructor && activeClassCode) {
        publishGlobalActiveSessionState(true, activeClassCode);
      }
    }
    publishRoomBroadcast({ action: 'PRESENCE_JOIN', peer: getMyPeerProfile() }, 1);
  };

  // Yükleme ekranının hiçbir koşulda takılı kalmaması için 2.2 sn güvenlik zamanlayıcısı
  setTimeout(() => {
    if (loader && !loader.classList.contains('hidden')) {
      loader.classList.add('hidden');
    }
  }, 2200);

  if (window.mqtt && typeof window.mqtt.connect === 'function') {
    MQTT_BROKER_URLS.forEach((brokerUrl) => {
      try {
        const client = window.mqtt.connect(brokerUrl, {
          clientId: `afet_${myPeerId}_${Math.random().toString(36).slice(2, 6)}`,
          clean: true,
          connectTimeout: 8000,
          reconnectPeriod: 2500,
          keepalive: 120,
          forceNativeWebSocket: true,
          timerVariant: 'auto'
        });

        client.on('connect', () => {
          client.subscribe([broadcastTopic, myDirectTopic, docStateTopic], { qos: 1 }, (err) => {
            if (!err) {
              markConnectedOnce();
            }
          });
        });

        client.on('message', (topic, messageBuffer) => {
          try {
            const raw = typeof messageBuffer === 'string'
              ? messageBuffer
              : new TextDecoder().decode(messageBuffer);
            if (!raw || !raw.trim()) return;
            const env = JSON.parse(raw);
            if (topic === docStateTopic) {
              if (!env || !env.ts || (Date.now() - env.ts > 4 * 3600 * 1000)) return;
              if (env.from === myPeerId) return;
              processIncomingEnvelope(env);
              return;
            }
            processIncomingEnvelope(env);
          } catch (e) {}
        });

        client.on('error', () => {});
        mqttClients.push(client);
      } catch (err) {
        console.warn("MQTT broker başlatılamadı:", brokerUrl, err);
      }
    });
  } else {
    // MQTT CDN yüklenmekte gecikirse 800ms sonra tekrar dene
    setTimeout(() => {
      if (window.mqtt && mqttClients.length === 0 && hasJoinedMeeting) {
        connectedRoomKey = "";
        connectToLiveRoom();
      } else {
        markConnectedOnce();
      }
    }, 800);
  }

  // 3. Arka Planda Kısıtlanmayan Periyodik Nabız (Web Worker + Yedek Zamanlayıcı) — Arka planda ses bağlantısını ASLA düşürmez!
  let lastHeartbeatRunAt = 0;
  const runPeriodicRoomHeartbeat = () => {
    if (!hasJoinedMeeting) return;
    const now = Date.now();
    if (now - lastHeartbeatRunAt < 2800) return;
    lastHeartbeatRunAt = now;

    ensureClassroomAudioStaysAliveInBackground();
    publishRoomBroadcast({ action: 'PRESENCE_HEARTBEAT', peer: getMyPeerProfile() }, 0);
    if (isInstructor && activeClassCode && (now - lastGlobalSessionPublishAt > 12000)) {
      publishGlobalActiveSessionState(true, activeClassCode);
    }

    let changed = false;
    roomPeers.forEach((peer, pid) => {
      if (isPeerRtcAlive(pid)) {
        // Aktif WebRTC ses/görüntü bağlantısı sürerken arka plan sekme kısıtlaması yüzünden katılımcıyı ASLA düşürme!
        peer.lastSeen = Math.max(peer.lastSeen || 0, now - 30000);
        return;
      }
      if (now - (peer.lastSeen || 0) > 180000) {
        roomPeers.delete(pid);
        closePeerConnection(pid);
        removeHandFromList(peer.name, pid);
        if (activeSyncedDocState && activeSyncedDocState.presenterPeerId === pid) {
          closePresentationArea(true);
        }
        if (activeQuizLiveStatus !== 'idle' && activeQuizMeta && activeQuizMeta.hostPeerId === pid) {
          closeLiveQuiz(true);
        }
        changed = true;
      }
    });
    if (changed) {
      renderClassroomPresenceUI();
    }
  };

  if (heartbeatTimer) clearInterval(heartbeatTimer);
  heartbeatTimer = setInterval(runPeriodicRoomHeartbeat, 4500);
  startBackgroundWorkerTicker(runPeriodicRoomHeartbeat, 4200);

  // 3.5 Eksik Slayt / Görsel Kendi Kendini İyileştiren Senkronizasyon Bekçisi
  if (docSyncWatchdogTimer) clearInterval(docSyncWatchdogTimer);
  docSyncWatchdogTimer = setInterval(() => {
    if (!hasJoinedMeeting || !activeSyncedDocState || isCurrentDocOwner()) return;
    if (activeSyncedDocState.docType === 'pptx') {
      const curSlide = pptxParsedSlides[currentPptxSlideIndex];
      if (!curSlide || curSlide._pendingSync) {
        requestDocSlidesFromRoom(activeSyncedDocState.docId, currentPptxSlideIndex);
      }
    } else if (activeSyncedDocState.docType === 'image' && !activeSyncedDocState.imageDataUrl) {
      requestDocSlidesFromRoom(activeSyncedDocState.docId, 0);
    }
  }, 1350);

  // 4. Sıkı 4G / Kurumsal Güvenlik Duvarı Arkasındaki Cihazlar İçin Akıllı Görsel Yedek Akışı (~3.8 FPS)
  if (snapshotFallbackTimer) clearInterval(snapshotFallbackTimer);
  snapshotFallbackTimer = setInterval(() => {
    maybeBroadcastFallbackSnapshot();
  }, 265);

  // 5. Gerçek Zamanlı WebRTC RTP Bayt Sağlığı İzleyici (WebRTC P2P Aktifse Röleyi Otomatik Susturur)
  if (rtcStatsMonitorTimer) clearInterval(rtcStatsMonitorTimer);
  rtcStatsMonitorTimer = setInterval(() => {
    monitorWebRtcStats();
  }, 1400);
}

function createSyncEnvelope(payload, targetPeerId = null) {
  return {
    msgId: `${myPeerId}_${Date.now()}_${Math.random().toString(36).slice(2, 7)}`,
    from: myPeerId,
    fromName: currentUserName,
    targetPeerId: targetPeerId || null,
    ts: Date.now(),
    payload
  };
}

function publishRetainedRoomDocState(docMeta) {
  if (!connectedRoomKey || !docMeta) return;
  const topic = `afet-portal-v3/${connectedRoomKey}/doc-state`;
  const env = createSyncEnvelope({ action: 'DOC_META', docMeta }, null);
  const serialized = JSON.stringify(env);
  mqttClients.forEach(c => {
    try {
      if (c && c.connected) c.publish(topic, serialized, { qos: 1, retain: true });
    } catch (e) {}
  });
}

function clearRetainedRoomDocState() {
  if (!connectedRoomKey) return;
  const topic = `afet-portal-v3/${connectedRoomKey}/doc-state`;
  mqttClients.forEach(c => {
    try {
      if (c && c.connected) c.publish(topic, '', { qos: 1, retain: true });
    } catch (e) {}
  });
}

function publishRoomBroadcast(payload, qos = 0) {
  if (!connectedRoomKey) return;
  const env = createSyncEnvelope(payload, null);
  seenSyncMsgIds.add(env.msgId);
  const serialized = JSON.stringify(env);
  const topic = `afet-portal-v3/${connectedRoomKey}/broadcast`;
  const safeQos = qos === 1 ? 1 : 0;

  mqttClients.forEach(c => {
    try {
      if (c && c.connected) c.publish(topic, serialized, { qos: safeQos });
    } catch (e) {}
  });
  if (localBroadcastChannel) {
    try { localBroadcastChannel.postMessage(env); } catch (e) {}
  }

  if (payload && isCurrentDocOwner() && activeSyncedDocState) {
    if (payload.action === 'DOC_META' && payload.docMeta) {
      publishRetainedRoomDocState(payload.docMeta);
    } else if (payload.action === 'DOC_SLIDE') {
      publishRetainedRoomDocState(buildDocMetaFromState(activeSyncedDocState));
    }
  } else if (payload && (payload.action === 'DOC_REMOVE' || payload.action === 'DOC_CLOSE' || payload.action === 'LESSON_ENDED')) {
    clearRetainedRoomDocState();
  }
}

function publishDirectToPeer(targetPeerId, payload, qos = 0) {
  if (!connectedRoomKey || !targetPeerId || targetPeerId === myPeerId) return;
  const env = createSyncEnvelope(payload, targetPeerId);
  seenSyncMsgIds.add(env.msgId);
  const serialized = JSON.stringify(env);
  const topic = `afet-portal-v3/${connectedRoomKey}/peer/${targetPeerId}`;
  const safeQos = qos === 1 ? 1 : 0;

  mqttClients.forEach(c => {
    try {
      if (c && c.connected) c.publish(topic, serialized, { qos: safeQos });
    } catch (e) {}
  });
  if (localBroadcastChannel) {
    try { localBroadcastChannel.postMessage(env); } catch (e) {}
  }
}

function processIncomingEnvelope(env) {
  if (!env || !env.msgId || !env.from || env.from === myPeerId) return;
  if (seenSyncMsgIds.has(env.msgId)) return;
  seenSyncMsgIds.add(env.msgId);
  if (seenSyncMsgIds.size > 1400) {
    const first = seenSyncMsgIds.values().next().value;
    seenSyncMsgIds.delete(first);
  }

  const senderPeerId = env.from;
  const senderName = env.fromName || "Katılımcı";
  const payload = env.payload;
  if (!payload || !payload.action) return;

  // Gönderenin son görülme zamanını tazele
  if (roomPeers.has(senderPeerId)) {
    roomPeers.get(senderPeerId).lastSeen = Date.now();
  }

  handleIncomingAfetSync(senderName, payload, senderPeerId);
}

// 3.1 NATIVE WEBRTC MESH + EVRENSEL 4G/CGNAT CANLI SES & GÖRÜNTÜ RÖLESİ + ARKA PLAN SES KORUMASI
function buildSubAudibleKeepAliveWavUrl() {
  if (silentKeepAliveWavUrl) return silentKeepAliveWavUrl;
  try {
    const sampleRate = 8000;
    const numSamples = 8000; // 1 saniye döngü
    const buffer = new ArrayBuffer(44 + numSamples * 2);
    const view = new DataView(buffer);
    const writeStr = (offset, str) => {
      for (let i = 0; i < str.length; i++) view.setUint8(offset + i, str.charCodeAt(i));
    };
    writeStr(0, 'RIFF');
    view.setUint32(4, 36 + numSamples * 2, true);
    writeStr(8, 'WAVE');
    writeStr(12, 'fmt ');
    view.setUint32(16, 16, true);
    view.setUint16(20, 1, true); // PCM
    view.setUint16(22, 1, true); // Mono
    view.setUint32(24, sampleRate, true);
    view.setUint32(28, sampleRate * 2, true);
    view.setUint16(32, 2, true);
    view.setUint16(34, 16, true);
    writeStr(36, 'data');
    view.setUint32(40, numSamples * 2, true);
    // -90 dBFS insan kulağının duyamayacağı ±1 LSB sinyal (iOS/Android'in sıfır-sessizlik uyku modunu engeller)
    for (let i = 0; i < numSamples; i++) {
      view.setInt16(44 + i * 2, (i & 1) ? 1 : -1, true);
    }
    const blob = new Blob([buffer], { type: 'audio/wav' });
    silentKeepAliveWavUrl = URL.createObjectURL(blob);
  } catch (e) {
    silentKeepAliveWavUrl = null;
  }
  return silentKeepAliveWavUrl;
}

function registerBackgroundMediaSession() {
  try {
    if ('mediaSession' in navigator) {
      if (typeof MediaMetadata !== 'undefined') {
        navigator.mediaSession.metadata = new MediaMetadata({
          title: 'TAGEP Canlı Eğitim Ses Bağlantısı',
          artist: currentUserName || 'Canlı Sınıf',
          album: activeClassCode ? `Ders: ${activeClassCode}` : 'TAGEP Canlı Eğitim'
        });
      }
      navigator.mediaSession.playbackState = 'playing';
      const resumeHandler = () => { ensureClassroomAudioStaysAliveInBackground(); };
      try { navigator.mediaSession.setActionHandler('play', resumeHandler); } catch (e) {}
      try { navigator.mediaSession.setActionHandler('pause', resumeHandler); } catch (e) {}
    }
  } catch (e) {}
}

function ensureBackgroundAudioKeepAliveLoop() {
  if (!hasJoinedMeeting) return;
  const container = document.getElementById('remoteAudioContainer');
  if (!container) return;
  if (!silentKeepAliveAudioEl || !document.body.contains(silentKeepAliveAudioEl)) {
    const wavUrl = buildSubAudibleKeepAliveWavUrl();
    if (!wavUrl) return;
    silentKeepAliveAudioEl = document.createElement('audio');
    silentKeepAliveAudioEl.id = 'bgAudioKeepAliveEl';
    silentKeepAliveAudioEl.src = wavUrl;
    silentKeepAliveAudioEl.loop = true;
    silentKeepAliveAudioEl.autoplay = true;
    silentKeepAliveAudioEl.playsInline = true;
    silentKeepAliveAudioEl.setAttribute('playsinline', '');
    silentKeepAliveAudioEl.volume = 0.02;
    silentKeepAliveAudioEl.addEventListener('pause', () => {
      if (hasJoinedMeeting && silentKeepAliveAudioEl) {
        silentKeepAliveAudioEl.play().catch(() => {});
      }
    });
    container.appendChild(silentKeepAliveAudioEl);
  }
  if (silentKeepAliveAudioEl.paused) {
    silentKeepAliveAudioEl.play().catch(() => {});
  }
  registerBackgroundMediaSession();
}

function ensureAudioContextReady() {
  try {
    if (!webAudioContext) {
      const Ctx = window.AudioContext || window.webkitAudioContext;
      if (Ctx) {
        webAudioContext = new Ctx();
        webAudioContext.onstatechange = () => {
          if (hasJoinedMeeting && webAudioContext && (webAudioContext.state === 'suspended' || webAudioContext.state === 'interrupted')) {
            webAudioContext.resume().catch(() => {});
          }
        };
      }
    }
    if (webAudioContext && (webAudioContext.state === 'suspended' || webAudioContext.state === 'interrupted')) {
      webAudioContext.resume().catch(() => {});
    }
  } catch (e) {}
  return webAudioContext;
}

function ensureClassroomAudioStaysAliveInBackground() {
  if (!hasJoinedMeeting) return;
  ensureAudioContextReady();
  ensureBackgroundAudioKeepAliveLoop();
  if (isMicOn && localLiveAudioStream) {
    localLiveAudioStream.getAudioTracks().forEach(t => {
      if (t.readyState === 'live' && !t.enabled) t.enabled = true;
    });
  }
  document.querySelectorAll('#remoteAudioContainer audio').forEach(a => {
    if (a.id === 'bgAudioKeepAliveEl') {
      if (a.paused) a.play().catch(() => {});
      return;
    }
    a.muted = false;
    if (a.paused && a.srcObject && a.srcObject.active) {
      a.play().catch(() => {});
    }
  });
}

function unlockAudioOnUserGesture() {
  const ctx = ensureAudioContextReady();
  if (ctx) {
    try {
      const buf = ctx.createBuffer(1, 1, 22050);
      const src = ctx.createBufferSource();
      src.buffer = buf;
      src.connect(ctx.destination);
      src.start(0);
    } catch (e) {}
  }
  ensureBackgroundAudioKeepAliveLoop();
  document.querySelectorAll('#remoteAudioContainer audio').forEach(a => {
    a.play().catch(() => {});
  });
}

document.addEventListener('pointerdown', () => {
  if (hasJoinedMeeting) unlockAudioOnUserGesture();
}, { passive: true });

function getActiveLocalVideoTrack() {
  if (isScreenSharing && localScreenStream) {
    const st = localScreenStream.getVideoTracks()[0];
    if (st && st.readyState === 'live') return st;
  }
  if (isCamOn && localLiveCameraStream) {
    const ct = localLiveCameraStream.getVideoTracks()[0];
    if (ct && ct.readyState === 'live') return ct;
  }
  return null;
}

function getActiveLocalAudioTrack() {
  if (isMicOn && localLiveAudioStream) {
    const at = localLiveAudioStream.getAudioTracks()[0];
    if (at && at.readyState === 'live') return at;
  }
  if (isScreenSharing && localScreenStream) {
    const sat = localScreenStream.getAudioTracks()[0];
    if (sat && sat.readyState === 'live') return sat;
  }
  return null;
}

function updateLocalRelaySourceVideo() {
  const relayVid = document.getElementById('localRelayCaptureVideo');
  if (!relayVid) return;
  const stream = getLocalDisplayStream();
  if (stream) {
    if (relayVid.srcObject !== stream) {
      relayVid.srcObject = stream;
    }
    relayVid.play().catch(() => {});
  } else {
    relayVid.srcObject = null;
  }
}

async function negotiateEntry(remotePeerId, entry) {
  if (!entry || !entry.pc || entry.pc.signalingState === 'closed') return;
  const pc = entry.pc;
  if (entry.makingOffer || pc.signalingState !== 'stable') {
    entry.needsNegotiation = true;
    return;
  }
  try {
    entry.makingOffer = true;
    entry.needsNegotiation = false;
    const offer = await pc.createOffer();
    if (pc.signalingState !== 'stable') {
      entry.needsNegotiation = true;
      return;
    }
    await pc.setLocalDescription(offer);
    if (pc.localDescription) {
      publishDirectToPeer(remotePeerId, {
        action: 'WEBRTC_SDP',
        description: {
          type: pc.localDescription.type,
          sdp: pc.localDescription.sdp
        }
      });
    }
  } catch (err) {
    console.warn("WebRTC negotiation error:", err);
  } finally {
    entry.makingOffer = false;
    if (entry.needsNegotiation && pc.signalingState === 'stable') {
      setTimeout(() => negotiateEntry(remotePeerId, entry), 60);
    }
  }
}

function ensurePeerConnection(remotePeerId) {
  if (!remotePeerId || remotePeerId === myPeerId || typeof RTCPeerConnection === 'undefined') return null;
  if (peerRtcMap.has(remotePeerId)) {
    const existing = peerRtcMap.get(remotePeerId);
    if (existing.pc.connectionState !== 'closed') {
      return existing;
    }
    closePeerConnection(remotePeerId);
  }

  const isPolite = myPeerId < remotePeerId;
  const pc = new RTCPeerConnection(RTC_CONFIGURATION);
  const entry = {
    pc,
    isPolite,
    makingOffer: false,
    ignoreOffer: false,
    needsNegotiation: false,
    pendingCandidates: [],
    iceBatch: [],
    iceTimer: null,
    dc: null,
    audioTransceiver: null,
    videoTransceiver: null,
    lastInVideoBytes: 0,
    lastInAudioBytes: 0,
    lastOutVideoBytes: 0,
    lastOutAudioBytes: 0,
    receivingRtcVideo: false,
    receivingRtcAudio: false,
    sendingRtcVideo: false,
    sendingRtcAudio: false
  };
  peerRtcMap.set(remotePeerId, entry);

  // Impolite (başlatıcı) taraf çift yönlü ses + görüntü kanallarını en baştan hazırlar; böylece başlangıçta SDP çakışması sıfırlanır
  if (!isPolite) {
    try {
      entry.audioTransceiver = pc.addTransceiver('audio', { direction: 'sendrecv' });
      entry.videoTransceiver = pc.addTransceiver('video', { direction: 'sendrecv' });
      entry.dc = pc.createDataChannel('afet-rtc');
    } catch (e) {}
    syncLocalTracksToEntry(entry);
  } else {
    // Polite taraf karşıdan Offer bekler; paket kaybı olursa 1.4 sn sonra kendisi başlatır
    setTimeout(() => {
      if (peerRtcMap.get(remotePeerId) === entry && pc.signalingState === 'stable' && !pc.remoteDescription) {
        try {
          if (!entry.audioTransceiver) entry.audioTransceiver = pc.addTransceiver('audio', { direction: 'sendrecv' });
          if (!entry.videoTransceiver) entry.videoTransceiver = pc.addTransceiver('video', { direction: 'sendrecv' });
          if (!entry.dc) entry.dc = pc.createDataChannel('afet-rtc');
          syncLocalTracksToEntry(entry);
          negotiateEntry(remotePeerId, entry);
        } catch (e) {}
      }
    }, 1400);
  }

  pc.onicecandidate = (ev) => {
    if (ev.candidate) {
      const candJson = ev.candidate.toJSON ? ev.candidate.toJSON() : {
        candidate: ev.candidate.candidate,
        sdpMid: ev.candidate.sdpMid,
        sdpMLineIndex: ev.candidate.sdpMLineIndex
      };
      entry.iceBatch.push(candJson);
      if (!entry.iceTimer) {
        entry.iceTimer = setTimeout(() => {
          const batch = entry.iceBatch.splice(0, entry.iceBatch.length);
          entry.iceTimer = null;
          if (batch.length > 0) {
            publishDirectToPeer(remotePeerId, { action: 'WEBRTC_ICE', candidates: batch });
          }
        }, 55);
      }
    }
  };

  pc.onnegotiationneeded = () => {
    negotiateEntry(remotePeerId, entry);
  };

  pc.onsignalingstatechange = () => {
    if (pc.signalingState === 'stable' && entry.needsNegotiation) {
      negotiateEntry(remotePeerId, entry);
    }
  };

  pc.ontrack = (ev) => {
    const track = ev.track;
    if (!track) return;

    if (track.kind === 'audio') {
      let aStream = remoteAudioStreams.get(remotePeerId);
      if (!aStream) {
        aStream = new MediaStream();
        remoteAudioStreams.set(remotePeerId, aStream);
      }
      aStream.getAudioTracks().forEach(old => {
        if (old.id !== track.id) aStream.removeTrack(old);
      });
      if (!aStream.getAudioTracks().some(t => t.id === track.id)) {
        aStream.addTrack(track);
      }
      attachRemoteAudioElement(remotePeerId, aStream);
      track.onunmute = () => attachRemoteAudioElement(remotePeerId, aStream);
    } else if (track.kind === 'video') {
      let vStream = remoteVideoStreams.get(remotePeerId);
      if (!vStream) {
        vStream = new MediaStream();
        remoteVideoStreams.set(remotePeerId, vStream);
      }
      vStream.getVideoTracks().forEach(old => {
        if (old.id !== track.id) vStream.removeTrack(old);
      });
      if (!vStream.getVideoTracks().some(t => t.id === track.id)) {
        vStream.addTrack(track);
      }
      track.onunmute = () => renderClassroomPresenceUI();
      track.onmute = () => renderClassroomPresenceUI();
      track.onended = () => renderClassroomPresenceUI();
      renderClassroomPresenceUI();
    }
  };

  pc.oniceconnectionstatechange = () => {
    if (pc.iceConnectionState === 'connected' || pc.iceConnectionState === 'completed') {
      renderClassroomPresenceUI();
    } else if (pc.iceConnectionState === 'failed') {
      entry.receivingRtcVideo = false;
      entry.receivingRtcAudio = false;
      entry.sendingRtcVideo = false;
      entry.sendingRtcAudio = false;
      try { pc.restartIce(); } catch (e) {}
      renderClassroomPresenceUI();
    }
  };

  return entry;
}

function bindEntryTransceivers(entry) {
  if (!entry || !entry.pc || typeof entry.pc.getTransceivers !== 'function') return;
  entry.audioTransceiver = null;
  entry.videoTransceiver = null;
  const transceivers = entry.pc.getTransceivers();
  transceivers.forEach(t => {
    if (t.stopped) return;
    const kind = (t.receiver && t.receiver.track && t.receiver.track.kind) ||
                 (t.sender && t.sender.track && t.sender.track.kind);
    if (kind === 'audio' && !entry.audioTransceiver) {
      entry.audioTransceiver = t;
    } else if (kind === 'video' && !entry.videoTransceiver) {
      entry.videoTransceiver = t;
    }
  });
}

function syncLocalTracksToEntry(entry) {
  if (!entry || !entry.pc || entry.pc.signalingState === 'closed') return;
  const pc = entry.pc;
  bindEntryTransceivers(entry);

  const vTrack = getActiveLocalVideoTrack();
  const aTrack = getActiveLocalAudioTrack();

  if (entry.videoTransceiver && entry.videoTransceiver.sender) {
    try {
      if (entry.videoTransceiver.direction !== 'sendrecv' && entry.videoTransceiver.direction !== 'stopped') {
        entry.videoTransceiver.direction = 'sendrecv';
      }
    } catch (e) {}
    entry.videoTransceiver.sender.replaceTrack(vTrack || null).catch(() => {});
  } else if (vTrack && pc.signalingState === 'stable') {
    try {
      entry.videoTransceiver = pc.addTransceiver(vTrack, { direction: 'sendrecv' });
    } catch (e) {}
  }

  if (entry.audioTransceiver && entry.audioTransceiver.sender) {
    try {
      if (entry.audioTransceiver.direction !== 'sendrecv' && entry.audioTransceiver.direction !== 'stopped') {
        entry.audioTransceiver.direction = 'sendrecv';
      }
    } catch (e) {}
    entry.audioTransceiver.sender.replaceTrack(aTrack || null).catch(() => {});
  } else if (aTrack && pc.signalingState === 'stable') {
    try {
      entry.audioTransceiver = pc.addTransceiver(aTrack, { direction: 'sendrecv' });
    } catch (e) {}
  }
}

function syncLocalTracksToAllPeers() {
  updateLocalRelaySourceVideo();
  peerRtcMap.forEach((entry, remotePeerId) => {
    syncLocalTracksToEntry(entry);
    if (entry.needsNegotiation && entry.pc && entry.pc.signalingState === 'stable') {
      negotiateEntry(remotePeerId, entry);
    }
  });
  publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() });
  renderClassroomPresenceUI();
  if (isCamOn || isScreenSharing) {
    setTimeout(() => maybeBroadcastFallbackSnapshot(true), 120);
  }
}

async function handleIncomingWebRtcSdp(remotePeerId, description) {
  const entry = ensurePeerConnection(remotePeerId);
  if (!entry || !description || !description.type || !description.sdp) return;
  const pc = entry.pc;

  try {
    const readyForOffer = !entry.makingOffer && (pc.signalingState === 'stable' || entry.isSettingRemoteAnswerPending);
    const offerCollision = description.type === 'offer' && !readyForOffer;
    entry.ignoreOffer = !entry.isPolite && offerCollision;
    if (entry.ignoreOffer) return;

    entry.isSettingRemoteAnswerPending = description.type === 'answer';
    if (offerCollision) {
      try { await pc.setLocalDescription({ type: 'rollback' }); } catch (e) {}
    }
    await pc.setRemoteDescription({ type: description.type, sdp: description.sdp });
    entry.isSettingRemoteAnswerPending = false;

    bindEntryTransceivers(entry);

    while (entry.pendingCandidates.length > 0) {
      const cand = entry.pendingCandidates.shift();
      try { await pc.addIceCandidate(cand); } catch (e) {}
    }

    if (description.type === 'offer') {
      syncLocalTracksToEntry(entry);
      const answer = await pc.createAnswer();
      await pc.setLocalDescription(answer);
      if (pc.localDescription) {
        publishDirectToPeer(remotePeerId, {
          action: 'WEBRTC_SDP',
          description: {
            type: pc.localDescription.type,
            sdp: pc.localDescription.sdp
          }
        });
      }
    }
  } catch (err) {
    entry.isSettingRemoteAnswerPending = false;
    console.warn("SDP işleme hatası:", err);
  }
}

async function handleIncomingWebRtcIce(remotePeerId, candidates) {
  const entry = ensurePeerConnection(remotePeerId);
  if (!entry || !Array.isArray(candidates)) return;
  if (entry.ignoreOffer) return;
  const pc = entry.pc;

  for (const cand of candidates) {
    if (!cand || typeof cand.candidate !== 'string') continue;
    if (pc.remoteDescription && pc.remoteDescription.type) {
      try { await pc.addIceCandidate(cand); } catch (e) {}
    } else {
      entry.pendingCandidates.push(cand);
    }
  }
}

async function monitorWebRtcStats() {
  if (!hasJoinedMeeting || peerRtcMap.size === 0) return;
  for (const [pid, entry] of peerRtcMap.entries()) {
    if (!entry || !entry.pc || entry.pc.connectionState === 'closed') continue;
    const iceOk = entry.pc.iceConnectionState === 'connected' || entry.pc.iceConnectionState === 'completed';
    if (!iceOk) {
      entry.receivingRtcVideo = false;
      entry.receivingRtcAudio = false;
      entry.sendingRtcVideo = false;
      entry.sendingRtcAudio = false;
      continue;
    }
    try {
      const stats = await entry.pc.getStats();
      let inV = 0, inA = 0, outV = 0, outA = 0;
      stats.forEach(report => {
        const kind = report.kind || report.mediaType;
        if (report.type === 'inbound-rtp' && !report.isRemote) {
          if (kind === 'video') inV += (report.bytesReceived || 0);
          else if (kind === 'audio') inA += (report.bytesReceived || 0);
        } else if (report.type === 'outbound-rtp' && !report.isRemote) {
          if (kind === 'video') outV += (report.bytesSent || 0);
          else if (kind === 'audio') outA += (report.bytesSent || 0);
        }
      });
      const prevReceivingV = entry.receivingRtcVideo;
      entry.receivingRtcVideo = inV > entry.lastInVideoBytes;
      entry.receivingRtcAudio = inA > entry.lastInAudioBytes;
      entry.sendingRtcVideo = outV > entry.lastOutVideoBytes;
      entry.sendingRtcAudio = outA > entry.lastOutAudioBytes;
      entry.lastInVideoBytes = inV;
      entry.lastInAudioBytes = inA;
      entry.lastOutVideoBytes = outV;
      entry.lastOutAudioBytes = outA;
      if (prevReceivingV !== entry.receivingRtcVideo) {
        renderClassroomPresenceUI();
      }
    } catch (e) {}
  }
}

function closePeerConnection(remotePeerId) {
  const entry = peerRtcMap.get(remotePeerId);
  if (entry) {
    if (entry.iceTimer) clearTimeout(entry.iceTimer);
    try { entry.pc.close(); } catch (e) {}
    peerRtcMap.delete(remotePeerId);
  }
  remoteVideoStreams.delete(remotePeerId);
  remoteAudioStreams.delete(remotePeerId);
  peerRelayAudioState.delete(remotePeerId);
  const audioEl = document.getElementById(`remote-audio-${remotePeerId}`);
  if (audioEl) audioEl.remove();
}

function attachRemoteAudioElement(remotePeerId, stream) {
  const container = document.getElementById('remoteAudioContainer');
  if (!container) return;
  let audioEl = document.getElementById(`remote-audio-${remotePeerId}`);
  if (!audioEl) {
    audioEl = document.createElement('audio');
    audioEl.id = `remote-audio-${remotePeerId}`;
    audioEl.autoplay = true;
    audioEl.playsInline = true;
    audioEl.setAttribute('playsinline', '');
    audioEl.addEventListener('pause', () => {
      // Başka programa geçildiğinde tarayıcı sesi duraklatmaya çalışırsa anında devam ettir
      if (hasJoinedMeeting && audioEl.srcObject && audioEl.srcObject.active) {
        setTimeout(() => {
          if (hasJoinedMeeting && audioEl.paused && audioEl.srcObject && audioEl.srcObject.active) {
            audioEl.play().catch(() => {});
          }
        }, 40);
      }
    });
    container.appendChild(audioEl);
  }
  if (audioEl.srcObject !== stream) {
    audioEl.srcObject = stream;
  }
  audioEl.muted = false;
  audioEl.volume = 1.0;
  ensureBackgroundAudioKeepAliveLoop();
  audioEl.play().catch(() => {
    const banner = document.getElementById('audioUnlockBanner');
    if (banner) banner.classList.remove('hidden');
  });
}

function unlockRemoteAudioPlayback() {
  const banner = document.getElementById('audioUnlockBanner');
  if (banner) banner.classList.add('hidden');
  unlockAudioOnUserGesture();
  showToast("Canlı sınıf ses çıkışı etkinleştirildi.");
}

function anyPeerNeedsVideoRelay() {
  if (roomPeers.size === 0) return false;
  let needed = false;
  roomPeers.forEach((_, pid) => {
    const entry = peerRtcMap.get(pid);
    if (!entry || !entry.sendingRtcVideo) {
      needed = true;
    }
  });
  return needed;
}

function anyPeerNeedsAudioRelay() {
  if (roomPeers.size === 0) return false;
  let needed = false;
  roomPeers.forEach((_, pid) => {
    const entry = peerRtcMap.get(pid);
    if (!entry || !entry.sendingRtcAudio) {
      needed = true;
    }
  });
  return needed;
}

// 4G / Simetrik CGNAT / Güvenlik Duvarı Arkasında veya WebRTC Kurulurken Kesintisiz Canlı Görüntü Rölesi
let offscreenSnapCanvas = null;
function maybeBroadcastFallbackSnapshot(forceFirstFrame = false) {
  if (!hasJoinedMeeting || (!isCamOn && !isScreenSharing) || roomPeers.size === 0) return;
  if (!forceFirstFrame && !anyPeerNeedsVideoRelay()) return;

  updateLocalRelaySourceVideo();
  let srcVid = document.getElementById('localRelayCaptureVideo');
  if (!srcVid || srcVid.readyState < 2 || !srcVid.videoWidth) {
    srcVid = document.querySelector(`#stage-tile-${CSS.escape(myPeerId)} video`);
  }
  if (!srcVid || srcVid.readyState < 2 || !srcVid.videoWidth || !srcVid.videoHeight) return;

  try {
    const vw = srcVid.videoWidth;
    const vh = srcVid.videoHeight;
    const maxDim = isScreenSharing ? 420 : 260;
    const scale = Math.min(1, maxDim / Math.max(vw, vh));
    const tw = Math.max(64, Math.round(vw * scale));
    const th = Math.max(64, Math.round(vh * scale));

    if (!offscreenSnapCanvas) {
      offscreenSnapCanvas = document.createElement('canvas');
    }
    if (offscreenSnapCanvas.width !== tw || offscreenSnapCanvas.height !== th) {
      offscreenSnapCanvas.width = tw;
      offscreenSnapCanvas.height = th;
    }
    const sctx = offscreenSnapCanvas.getContext('2d');
    sctx.drawImage(srcVid, 0, 0, tw, th);
    const quality = isScreenSharing ? 0.50 : 0.46;
    const dataUrl = offscreenSnapCanvas.toDataURL('image/jpeg', quality);
    if (dataUrl && dataUrl.length < 48000) {
      publishRoomBroadcast({ action: 'LIVE_SNAPSHOT', dataUrl });
    }
  } catch (e) {}
}

function applyPeerSnapshotFrame(senderPeerId, dataUrl) {
  if (!senderPeerId || !dataUrl || !roomPeers.has(senderPeerId)) return;
  const p = roomPeers.get(senderPeerId);
  p.snapshotDataUrl = dataUrl;
  if (!p.isCamOn && !p.isScreenSharing) {
    p.isCamOn = true;
  }

  const entry = peerRtcMap.get(senderPeerId);
  const rtcVideoFlowing = Boolean(entry && entry.receivingRtcVideo);

  // 1. Ana sahne kartını tüm DOM'u yeniden kurmadan anında güncelle (60fps performans)
  const tile = document.getElementById(`stage-tile-${senderPeerId}`);
  if (tile) {
    const vidEl = tile.querySelector('.tile-video');
    const snapEl = tile.querySelector('.tile-snapshot');
    const avatarWrap = tile.querySelector('.tile-avatar-wrap');
    const vidActuallyPlaying = rtcVideoFlowing && vidEl && vidEl.videoWidth > 0 && !vidEl.classList.contains('hidden');
    if (!vidActuallyPlaying && snapEl) {
      snapEl.src = dataUrl;
      snapEl.style.objectFit = p.isScreenSharing ? 'contain' : 'cover';
      snapEl.classList.remove('hidden');
      if (avatarWrap) avatarWrap.classList.add('hidden');
    }
  } else {
    renderClassroomPresenceUI();
  }

  // 2. Üst şerit küçük kamera ekranını (hem eğitmen hem katılımcılar için) anında güncelle
  if (p.isInstructor) {
    const stripVideo = document.getElementById('stripInstructorLiveVideo');
    const stripSnap = document.getElementById('stripInstructorSnapshot');
    const stripAvatar = document.getElementById('stripInstructorAvatarIcon');
    const stripDot = document.getElementById('stripInstructorLiveDot');
    const stripVidPlaying = rtcVideoFlowing && stripVideo && stripVideo.videoWidth > 0 && !stripVideo.classList.contains('hidden');
    if (!stripVidPlaying && stripSnap) {
      stripSnap.src = dataUrl;
      stripSnap.classList.remove('hidden');
      if (stripAvatar) stripAvatar.classList.add('hidden');
      if (stripDot) stripDot.classList.remove('hidden');
    }
  } else {
    const stripCard = document.getElementById(`strip-cam-${senderPeerId}`);
    if (stripCard) {
      const sv = stripCard.querySelector('.strip-peer-video');
      const ss = stripCard.querySelector('.strip-peer-snapshot');
      const sa = stripCard.querySelector('.strip-peer-avatar');
      const svPlaying = rtcVideoFlowing && sv && sv.videoWidth > 0 && !sv.classList.contains('hidden');
      if (!svPlaying && ss) {
        ss.src = dataUrl;
        ss.classList.remove('hidden');
        if (sv) sv.classList.add('hidden');
        if (sa) sa.classList.add('hidden');
      }
    }
  }
}

// 4G / CGNAT Arkasında Kesintisiz Canlı Ses Rölesi (8kHz G.711 μ-Law Jitter-Buffered)
function handleIncomingRelayAudio(senderPeerId, payload) {
  if (!senderPeerId || senderPeerId === myPeerId || !payload || !payload.u8) return;

  // Eğer bu katılımcıdan WebRTC P2P ses paketleri zaten geliyorsa çift ses (eko) olmaması için röleyi atla
  const entry = peerRtcMap.get(senderPeerId);
  const audioEl = document.getElementById(`remote-audio-${senderPeerId}`);
  if (entry && entry.receivingRtcAudio && audioEl && !audioEl.paused && !audioEl.muted) {
    return;
  }

  const ctx = ensureAudioContextReady();
  if (!ctx) return;
  if (ctx.state === 'suspended') {
    const banner = document.getElementById('audioUnlockBanner');
    if (banner) banner.classList.remove('hidden');
    return;
  }

  try {
    const binStr = atob(payload.u8);
    const len = binStr.length;
    if (len < 80) return;

    const sampleRate = Number(payload.sr) || 8000;
    const audioBuf = ctx.createBuffer(1, len, sampleRate);
    const channel = audioBuf.getChannelData(0);
    for (let i = 0; i < len; i++) {
      channel[i] = MULAW_DECODE_TABLE[binStr.charCodeAt(i) & 0xff];
    }

    let st = peerRelayAudioState.get(senderPeerId);
    if (!st) {
      st = { nextPlayTime: 0, lastChunkAt: 0 };
      peerRelayAudioState.set(senderPeerId, st);
    }

    const now = ctx.currentTime;
    if (st.nextPlayTime < now || (now - st.lastChunkAt) > 1.2) {
      st.nextPlayTime = now + 0.085; // 85ms pürüzsüz tampon
    } else if (st.nextPlayTime > now + 0.65) {
      st.nextPlayTime = now + 0.12;
    }
    st.lastChunkAt = now;

    const src = ctx.createBufferSource();
    src.buffer = audioBuf;
    src.connect(ctx.destination);
    src.start(st.nextPlayTime);
    st.nextPlayTime += audioBuf.duration;
  } catch (e) {}
}

// 3.2 CANLI SAHNE, ÜST ŞERİT VE KATILIMCI LİSTESİ BİRLEŞİK GÖRÜNÜM MOTORU
function upsertRemotePeer(peerData, isNewJoin = false) {
  if (!peerData || !peerData.peerId || peerData.peerId === myPeerId) return;
  const existing = roomPeers.get(peerData.peerId);
  const merged = {
    ...(existing || {}),
    ...peerData,
    lastSeen: Date.now()
  };
  if (!merged.isCamOn && !merged.isScreenSharing) {
    merged.snapshotDataUrl = null;
  }
  roomPeers.set(peerData.peerId, merged);

  // El kaldırma listesini senkronize et
  if (merged.isHandRaised) {
    addHandToList(merged.name, merged.peerId);
  } else {
    removeHandFromList(merged.name, merged.peerId);
  }

  // Konuşma göstergesini senkronize et
  if (merged.isSpeaking && merged.isMicOn) {
    setSpeakingState(merged.name, true);
  }

  // WebRTC bağlantısını hazırla
  ensurePeerConnection(peerData.peerId);

  // Aktif sunum sahibi (presenterPeerId) varsa tüm bağlı cihazları (diğer eğitmenler dahil) otomatik senkronize et
  if (merged.activeDoc && merged.activeDoc.docId && merged.activeDoc.presenterPeerId === merged.peerId && hasJoinedMeeting && !isCurrentDocOwner()) {
    const remoteDoc = merged.activeDoc;
    const localDocId = activeSyncedDocState && activeSyncedDocState.docId;
    if (localDocId !== remoteDoc.docId) {
      const nowTs = Date.now();
      if (!window._lastHeartbeatDocSyncAt || nowTs - window._lastHeartbeatDocSyncAt > 2000) {
        window._lastHeartbeatDocSyncAt = nowTs;
        publishDirectToPeer(merged.peerId, { action: 'REQUEST_ROOM_STATE', peer: getMyPeerProfile() }, 1);
      }
    } else {
      if (activeSyncedDocState.docType === 'pptx' && typeof remoteDoc.slideIndex === 'number' && currentPptxSlideIndex !== remoteDoc.slideIndex) {
        activeSyncedDocState.slideIndex = remoteDoc.slideIndex;
        renderPptxSlide(remoteDoc.slideIndex);
      }
      if (remoteDoc.view === 'doc' && currentMainView !== 'doc' && activeQuizLiveStatus === 'idle') {
        switchMainView('doc', true);
      }
    }
  }

  // Aktif test sahibi (hostPeerId) varsa tüm bağlı cihazları (diğer eğitmenler dahil) otomatik senkronize et
  if (merged.activeQuiz && merged.activeQuiz.quizId && merged.activeQuiz.hostPeerId === merged.peerId && hasJoinedMeeting && !isCurrentQuizOwner()) {
    const remoteQuiz = merged.activeQuiz;
    const localQuizId = activeQuizMeta && activeQuizMeta.quizId;
    if (localQuizId !== remoteQuiz.quizId || activeQuizLiveStatus === 'idle') {
      const nowTs = Date.now();
      if (!window._lastHeartbeatQuizSyncAt || nowTs - window._lastHeartbeatQuizSyncAt > 1800) {
        window._lastHeartbeatQuizSyncAt = nowTs;
        publishDirectToPeer(merged.peerId, { action: 'REQUEST_ROOM_STATE', peer: getMyPeerProfile() }, 1);
      }
    } else {
      if (remoteQuiz.status === 'finished' && activeQuizLiveStatus !== 'finished') {
        activeQuizLiveStatus = 'finished';
        showQuizResults();
      } else if (remoteQuiz.status === 'question') {
        if (typeof remoteQuiz.index === 'number' && remoteQuiz.index !== currentQuizIndex) {
          currentQuizIndex = remoteQuiz.index;
          activeQuizLiveStatus = 'question';
          renderQuizQuestion(currentQuizIndex);
        }
        if (remoteQuiz.isAnswerRevealed && !isAnswerRevealed) {
          revealAnswer(true);
        }
      }
      if (currentMainView !== 'quiz') {
        switchMainView('quiz', true);
      }
    }
  }

  if (isNewJoin && !existing) {
    showToast(`${merged.name} derse katıldı.`);
  }

  renderClassroomPresenceUI();
}

function getAllClassroomParticipantsOrdered() {
  const me = { ...getMyPeerProfile(), isSelf: true };
  const all = [me];
  roomPeers.forEach(p => {
    all.push({ ...p, isSelf: false });
  });
  // Sıralama: 1. Eğitmen, 2. Ekran paylaşan / Kamerası açık olan, 3. Siz, 4. Diğerleri
  all.sort((a, b) => {
    if (a.isInstructor !== b.isInstructor) return a.isInstructor ? -1 : 1;
    const aVideo = a.isScreenSharing || a.isCamOn;
    const bVideo = b.isScreenSharing || b.isCamOn;
    if (aVideo !== bVideo) return aVideo ? -1 : 1;
    if (a.isSelf !== b.isSelf) return a.isSelf ? -1 : 1;
    return String(a.name).localeCompare(String(b.name), 'tr');
  });
  return all;
}

function getLocalDisplayStream() {
  if (isScreenSharing && localScreenStream) return localScreenStream;
  if (isCamOn && localLiveCameraStream) return localLiveCameraStream;
  return null;
}

function hasLiveVideoTrack(stream) {
  if (!stream) return false;
  const tracks = stream.getVideoTracks();
  return tracks.length > 0 && tracks.some(t => t.readyState === 'live');
}

function renderClassroomPresenceUI() {
  const allPeople = getAllClassroomParticipantsOrdered();
  const totalOnline = allPeople.length;
  const activeScreenSharer = allPeople.find(p => p.isScreenSharing) || null;
  const anyCamActive = allPeople.some(p => p.isCamOn || p.isScreenSharing);
  const focusModeActive = document.body.classList.contains('presentation-focus-mode') || document.body.classList.contains('quiz-focus-mode');

  // Ekran paylaşımında şeridi gizle; sunum modunda yalnızca kamerası açık olan varsa göster
  const stripBar = document.getElementById('cameraStripBar');
  if (stripBar) {
    const shouldHideStrip = Boolean(activeScreenSharer) || (focusModeActive && !anyCamActive);
    stripBar.classList.toggle('hidden', shouldHideStrip);
  }
  const stopShareFloating = document.getElementById('floatingStopShareBtn');
  if (stopShareFloating) {
    stopShareFloating.classList.toggle('hidden', !isScreenSharing);
  }

  // 1. Üst Bar Canlı Kişi Sayısı
  const countEl = document.getElementById('headerOnlineCountText');
  if (countEl) countEl.textContent = String(totalOnline);

  // 2. Üst Şerit #1: Eğitmen Kartı (YALNIZCA KAMERASI AÇIKSA ÜST SATIRDA GÖRÜNÜR)
  const activeInstructor = allPeople.find(p => p.isInstructor) || null;
  const instCard = document.getElementById('instructorCameraCard');
  const instCamOn = Boolean(activeInstructor && (activeInstructor.isCamOn || activeInstructor.isScreenSharing));
  if (instCard) instCard.classList.toggle('hidden', !instCamOn);
  const stripName = document.getElementById('stripInstructorName');
  const stripStatus = document.getElementById('stripInstructorCamStatus');
  const stripVideo = document.getElementById('stripInstructorLiveVideo');
  const stripSnap = document.getElementById('stripInstructorSnapshot');
  const stripAvatar = document.getElementById('stripInstructorAvatarIcon');
  const stripDot = document.getElementById('stripInstructorLiveDot');

  if (activeInstructor) {
    if (stripName) {
      stripName.textContent = activeInstructor.name + (activeInstructor.isSelf ? " (Siz)" : "");
    }
    const instHideSelfShare = activeInstructor.isSelf && activeInstructor.isScreenSharing;
    const instHasVideo = (activeInstructor.isCamOn || activeInstructor.isScreenSharing) && !instHideSelfShare;
    const instStream = activeInstructor.isSelf
      ? getLocalDisplayStream()
      : remoteVideoStreams.get(activeInstructor.peerId);

    if (instHasVideo && instStream && hasLiveVideoTrack(instStream)) {
      const instEntry = activeInstructor.isSelf ? null : peerRtcMap.get(activeInstructor.peerId);
      const rtcReady = activeInstructor.isSelf ||
        Boolean(instEntry && instEntry.receivingRtcVideo) ||
        Boolean(stripVideo && stripVideo.videoWidth > 0);
      if (stripVideo && stripVideo.srcObject !== instStream) {
        stripVideo.srcObject = instStream;
        stripVideo.onloadeddata = () => renderClassroomPresenceUI();
        stripVideo.play().catch(() => {});
      }
      if (rtcReady) {
        if (stripVideo) stripVideo.classList.remove('hidden');
        if (stripSnap) stripSnap.classList.add('hidden');
      } else if (activeInstructor.snapshotDataUrl && stripSnap) {
        stripSnap.src = activeInstructor.snapshotDataUrl;
        stripSnap.classList.remove('hidden');
        if (stripVideo) stripVideo.classList.add('hidden');
      } else if (stripVideo) {
        stripVideo.classList.remove('hidden');
      }
      if (stripAvatar) stripAvatar.classList.add('hidden');
      if (stripDot) stripDot.classList.remove('hidden');
    } else if (instHasVideo && !activeInstructor.isSelf && activeInstructor.snapshotDataUrl) {
      if (stripVideo) stripVideo.classList.add('hidden');
      if (stripSnap) {
        stripSnap.src = activeInstructor.snapshotDataUrl;
        stripSnap.classList.remove('hidden');
      }
      if (stripAvatar) stripAvatar.classList.add('hidden');
      if (stripDot) stripDot.classList.remove('hidden');
    } else {
      if (stripVideo) {
        stripVideo.classList.add('hidden');
        stripVideo.srcObject = null;
      }
      if (stripSnap) stripSnap.classList.add('hidden');
      if (stripAvatar) stripAvatar.classList.remove('hidden');
      if (stripDot) stripDot.classList.toggle('hidden', !activeInstructor.isMicOn);
    }

    if (stripStatus) {
      if (activeInstructor.isScreenSharing) {
        stripStatus.className = "text-[9px] text-amber-300 font-semibold flex items-center gap-1";
        stripStatus.innerHTML = '<i class="fa-solid fa-desktop text-[8px]"></i> Ekran Paylaşıyor';
      } else if (activeInstructor.isCamOn) {
        stripStatus.className = "text-[9px] text-emerald-400 font-semibold flex items-center gap-1";
        stripStatus.innerHTML = '<i class="fa-solid fa-video text-[8px]"></i> Kamera Açık';
      } else if (activeInstructor.isMicOn) {
        stripStatus.className = "text-[9px] text-emerald-300 font-semibold flex items-center gap-1";
        stripStatus.innerHTML = '<i class="fa-solid fa-microphone text-[8px]"></i> Ses Açık';
      } else {
        stripStatus.className = "text-[9px] text-slate-400 font-semibold flex items-center gap-1";
        stripStatus.innerHTML = '<i class="fa-solid fa-circle-check text-emerald-400 text-[8px]"></i> Odada Aktif';
      }
    }
  } else {
    if (stripName) stripName.textContent = "Eğitmen Bekleniyor...";
    if (stripStatus) {
      stripStatus.className = "text-[9px] text-slate-400 font-semibold flex items-center gap-1";
      stripStatus.innerHTML = '<i class="fa-solid fa-clock text-[8px]"></i> Henüz bağlanmadı';
    }
    if (stripVideo) { stripVideo.classList.add('hidden'); stripVideo.srcObject = null; }
    if (stripSnap) stripSnap.classList.add('hidden');
    if (stripAvatar) stripAvatar.classList.remove('hidden');
    if (stripDot) stripDot.classList.add('hidden');
  }

  // 4. Üst Şerit #3: Yalnızca Kamerası Açık Olan Katılımcılar Tek Satırda (Yan Kaydırmalı)
  const extraContainer = document.getElementById('extraCamerasContainer');
  if (extraContainer) {
    const nonInstructorPeople = allPeople.filter(p => !p.isInstructor && (p.isCamOn || p.isScreenSharing));
    const validStripIds = new Set(nonInstructorPeople.map(p => `strip-cam-${p.peerId}`));
    Array.from(extraContainer.children).forEach(ch => {
      if (!validStripIds.has(ch.id)) ch.remove();
    });

    nonInstructorPeople.forEach(p => {
      const cid = `strip-cam-${p.peerId}`;
      let card = document.getElementById(cid);
      const initial = String(p.name || 'K').trim().charAt(0).toUpperCase() || 'K';
      if (!card) {
        card = document.createElement('div');
        card.id = cid;
        card.innerHTML = `
          <div class="strip-peer-media relative w-8 h-8 sm:w-10 sm:h-10 rounded-lg border flex items-center justify-center font-black text-xs shrink-0 overflow-hidden">
            <span class="strip-peer-avatar"></span>
            <img draggable="false" class="strip-peer-snapshot hidden absolute inset-0 w-full h-full object-cover" alt="Katılımcı Yayını">
            <video autoplay playsinline muted disablePictureInPicture disableRemotePlayback controlsList="nodownload nofullscreen noremoteplayback" class="strip-peer-video hidden absolute inset-0 w-full h-full object-cover"></video>
            <span class="strip-peer-live-dot hidden absolute -top-0.5 -right-0.5 w-2 h-2 rounded-full bg-emerald-400 ring-1 ring-slate-950 animate-pulse"></span>
          </div>
          <div class="text-left min-w-0 flex-1">
            <div class="text-[11px] font-bold text-white flex items-center gap-1 min-w-0">
              <span class="strip-peer-name truncate"></span>
              <span class="strip-peer-self-badge hidden text-[8px] bg-slate-800 text-amber-300 px-1 rounded font-black shrink-0">SİZ</span>
              <span class="strip-peer-hand-badge hidden shrink-0" title="Söz İstiyor">✋</span>
            </div>
            <div class="strip-peer-status text-[9px] font-semibold flex items-center gap-1 truncate"></div>
          </div>
        `;
        const svCreated = card.querySelector('.strip-peer-video');
        if (svCreated) svCreated.onloadeddata = () => renderClassroomPresenceUI();
        extraContainer.appendChild(card);
      }

      const borderCls = p.isHandRaised
        ? 'border-amber-400 ring-1 ring-amber-400/50'
        : (p.isSpeaking && p.isMicOn ? 'border-emerald-400' : (p.isCamOn || p.isScreenSharing ? 'border-emerald-500/80' : 'border-slate-700'));
      card.className = `relative bg-slate-950 border ${borderCls} rounded-xl px-2 py-1.5 flex items-center gap-1.5 shadow shrink-0 max-w-[160px] sm:max-w-[210px]`;

      const mediaBox = card.querySelector('.strip-peer-media');
      const avEl = card.querySelector('.strip-peer-avatar');
      const svEl = card.querySelector('.strip-peer-video');
      const ssEl = card.querySelector('.strip-peer-snapshot');
      const dotEl = card.querySelector('.strip-peer-live-dot');
      const nameEl = card.querySelector('.strip-peer-name');
      const selfEl = card.querySelector('.strip-peer-self-badge');
      const handEl = card.querySelector('.strip-peer-hand-badge');
      const stEl = card.querySelector('.strip-peer-status');

      const pWantsVideo = p.isCamOn || p.isScreenSharing;
      const hideSelfShareMedia = p.isSelf && p.isScreenSharing;
      if (mediaBox) {
        mediaBox.className = `strip-peer-media relative w-9 h-9 sm:w-10 sm:h-10 aspect-square rounded-lg border flex items-center justify-center font-black text-xs shrink-0 overflow-hidden transition-all ${p.isSelf ? 'bg-[#042852] border-[#0074C8]/80 text-[#A9CDE6]' : 'bg-[#073363] border-[#75A7CA]/40 text-slate-200'}`;
      }
      if (avEl) avEl.textContent = initial;
      if (nameEl) nameEl.textContent = p.name;
      if (selfEl) selfEl.classList.toggle('hidden', !p.isSelf);
      if (handEl) handEl.classList.toggle('hidden', !p.isHandRaised);
      const pStream = p.isSelf ? getLocalDisplayStream() : remoteVideoStreams.get(p.peerId);
      const pHasTrack = pWantsVideo && !hideSelfShareMedia && pStream && hasLiveVideoTrack(pStream);
      const pEntry = p.isSelf ? null : peerRtcMap.get(p.peerId);
      const pRtcReady = p.isSelf || Boolean(pEntry && pEntry.receivingRtcVideo) || Boolean(svEl && svEl.videoWidth > 0);

      if (pHasTrack && svEl) {
        if (svEl.srcObject !== pStream) {
          svEl.srcObject = pStream;
          svEl.play().catch(() => {});
        }
        if (pRtcReady) {
          svEl.classList.remove('hidden');
          if (ssEl) ssEl.classList.add('hidden');
        } else if (p.snapshotDataUrl && ssEl) {
          ssEl.src = p.snapshotDataUrl;
          ssEl.classList.remove('hidden');
          svEl.classList.add('hidden');
        } else {
          svEl.classList.remove('hidden');
        }
        if (avEl) avEl.classList.add('hidden');
        if (dotEl) dotEl.classList.remove('hidden');
      } else if (pWantsVideo && !p.isSelf && p.snapshotDataUrl && ssEl) {
        if (svEl) svEl.classList.add('hidden');
        ssEl.src = p.snapshotDataUrl;
        ssEl.classList.remove('hidden');
        if (avEl) avEl.classList.add('hidden');
        if (dotEl) dotEl.classList.remove('hidden');
      } else {
        if (svEl) {
          svEl.classList.add('hidden');
          if (svEl.srcObject) svEl.srcObject = null;
        }
        if (ssEl) ssEl.classList.add('hidden');
        if (avEl) avEl.classList.remove('hidden');
        if (dotEl) dotEl.classList.toggle('hidden', !p.isMicOn);
      }

      if (stEl) {
        stEl.className = `strip-peer-status text-[9px] font-semibold flex items-center gap-1 truncate ${p.isCamOn || p.isMicOn ? 'text-emerald-400' : 'text-slate-400'}`;
        stEl.innerHTML = `<i class="fa-solid ${p.isCamOn ? 'fa-video' : (p.isMicOn ? 'fa-microphone' : 'fa-microphone-slash')} text-[8px] shrink-0"></i><span class="truncate">${p.isScreenSharing ? 'Ekran Paylaşıyor' : (p.isCamOn ? 'Kamera Açık' : (p.isMicOn ? 'Ses Açık' : 'Katılımcı'))}</span>`;
      }
    });
  }

  // 5. Ana Sahne Canlı Katılımcı & Video Izgarası (#liveParticipantsGrid)
  renderMainVideoGrid(allPeople);

  // 6. Eğitmen Masası Katılımcı Listesi
  renderInstructorParticipantsList();

  // 7. Herkese Açık Katılımcılar Modalı (Açıksa Canlı Güncelle)
  const allModal = document.getElementById('allParticipantsModal');
  if (allModal && !allModal.classList.contains('hidden')) {
    renderAllParticipantsModalList(allPeople);
  }
}

function computeSquareTileSize(availW, availH, count) {
  const w = Math.max(200, availW);
  const h = Math.max(160, availH);
  const gap = window.innerWidth >= 640 ? 14 : 10;
  let bestSize = 0;
  const maxCols = Math.min(4, Math.max(1, count));
  for (let cols = 1; cols <= maxCols; cols++) {
    const rows = Math.ceil(count / cols);
    const cellW = Math.floor((w - gap * (cols - 1)) / cols);
    const cellH = Math.floor((h - gap * (rows - 1)) / rows);
    const fitSide = Math.min(cellW, cellH);
    if (fitSide > bestSize) {
      bestSize = fitSide;
    }
  }
  const maxCap = count === 1 ? 440 : (count === 2 ? 390 : 340);
  const minFloor = count <= 2 ? 150 : 132;
  let overflow = false;
  let side = bestSize;
  if (side < minFloor) {
    side = Math.min(minFloor, Math.max(115, w - 8));
    overflow = true;
  }
  side = Math.min(maxCap, Math.max(115, Math.floor(side)));
  return { side, overflow };
}

function renderMainVideoGrid(allPeople) {
  const grid = document.getElementById('liveParticipantsGrid');
  if (!grid) return;

  // Ekran paylaşımı aktifse katılımcıları gizle ve yalnızca paylaşılan ekranı tam sahne göster
  const screenSharer = allPeople.find(p => p.isScreenSharing) || null;
  const mainStage = document.getElementById('mainCameraStage');
  if (mainStage) {
    mainStage.className = screenSharer
      ? "relative z-10 w-full h-full flex-1 flex flex-col p-1.5 sm:p-2 overflow-hidden"
      : "relative z-10 w-full h-full flex-1 flex flex-col p-2.5 sm:p-4 overflow-y-auto";
  }

  // Sadece konuşan/eğitmen filtresi aktifse filtrele (Ancak kendi kartını ve eğitmeni her zaman tut)
  const visiblePeople = screenSharer
    ? [screenSharer]
    : (onlySpeakerMode
      ? allPeople.filter(p => p.isInstructor || p.isSelf || p.isSpeaking || p.isCamOn || p.isScreenSharing)
      : allPeople);

  const count = visiblePeople.length;
  const stageW = mainStage && mainStage.clientWidth > 0 ? mainStage.clientWidth - (window.innerWidth >= 640 ? 32 : 20) : (window.innerWidth - 32);
  const stageH = mainStage && mainStage.clientHeight > 0 ? mainStage.clientHeight - (window.innerWidth >= 640 ? 32 : 20) : (window.innerHeight * 0.55);
  const squareMetrics = screenSharer ? { side: 0, overflow: false } : computeSquareTileSize(stageW, stageH, Math.max(1, count));

  if (screenSharer) {
    grid.className = "flex-1 flex items-center justify-center min-h-[210px] h-full w-full";
  } else {
    grid.className = `flex-1 w-full min-h-full flex flex-wrap items-center justify-center ${squareMetrics.overflow ? 'content-start' : 'content-center'} gap-2.5 sm:gap-3.5`;
  }

  const validTileIds = new Set(visiblePeople.map(p => `stage-tile-${p.peerId}`));
  Array.from(grid.children).forEach(child => {
    if (!validTileIds.has(child.id)) child.remove();
  });

  visiblePeople.forEach((p) => {
    const tileId = `stage-tile-${p.peerId}`;
    let tile = document.getElementById(tileId);
    if (!tile) {
      tile = document.createElement('div');
      tile.id = tileId;
      tile.innerHTML = `
        <video autoplay playsinline muted disablePictureInPicture disableRemotePlayback controlsList="nodownload nofullscreen noremoteplayback" class="tile-video hidden absolute inset-0 w-full h-full object-cover bg-black"></video>
        <img draggable="false" class="tile-snapshot hidden absolute inset-0 w-full h-full object-cover bg-black" alt="Canlı Görüntü">
        <div class="tile-avatar-wrap relative z-10 w-full max-w-full flex flex-col items-center justify-center text-center px-3 pt-8 pb-11 select-none min-w-0">
          <div class="tile-avatar-circle w-12 h-12 sm:w-20 sm:h-20 rounded-2xl sm:rounded-3xl flex items-center justify-center text-xl sm:text-3xl font-black mb-1.5 shadow-xl border-2 shrink-0"></div>
          <div class="tile-subtitle text-[10.5px] sm:text-xs font-semibold truncate max-w-full px-2"></div>
        </div>
        <div class="tile-top-badges absolute top-2 left-2 right-2 z-20 flex items-center justify-between gap-1.5 pointer-events-none"></div>
        <div class="tile-bottom-bar absolute bottom-2 left-2 right-2 z-20 flex items-center justify-between gap-2 pointer-events-none min-w-0"></div>
      `;
      const createdVid = tile.querySelector('.tile-video');
      if (createdVid) {
        createdVid.onloadeddata = () => renderClassroomPresenceUI();
        createdVid.onplaying = () => renderClassroomPresenceUI();
      }
      tile.addEventListener('click', () => {
        spotlightPeerId = (spotlightPeerId === p.peerId) ? null : p.peerId;
        renderClassroomPresenceUI();
      });
      grid.appendChild(tile);
    }

    const wantsVideo = p.isCamOn || p.isScreenSharing;
    const isScreenOnlyMode = Boolean(screenSharer && p.isScreenSharing);
    const isSelfScreenPreviewSuppressed = Boolean(isScreenOnlyMode && p.isSelf);
    const isSpotlit = Boolean(spotlightPeerId && spotlightPeerId === p.peerId && count > 1);
    const bgThemeCls = isScreenOnlyMode ? 'bg-slate-950' : (wantsVideo ? `bg-theme-${p.virtualBg || 'original'}` : 'bg-theme-original');
    const ringCls = isScreenOnlyMode
      ? 'border-[#0074C8]/80'
      : (isSpotlit
        ? 'border-amber-400 ring-2 ring-amber-400/70'
        : (p.isSpeaking && p.isMicOn
          ? 'border-emerald-400 ring-2 ring-emerald-400/60'
          : (p.isHandRaised ? 'border-amber-400 ring-2 ring-amber-400/50' : (p.isInstructor ? 'border-[#0074C8]/80' : 'border-slate-800'))));

    if (isScreenOnlyMode) {
      tile.style.width = '';
      tile.style.height = '';
      tile.style.flex = '';
      tile.className = `relative rounded-2xl border-2 ${ringCls} ${bgThemeCls} w-full h-full min-h-[240px] overflow-hidden flex items-center justify-center shadow-xl transition-all duration-200`;
    } else {
      tile.style.width = `${squareMetrics.side}px`;
      tile.style.height = `${squareMetrics.side}px`;
      tile.style.flex = '0 0 auto';
      tile.className = `participant-square-tile relative rounded-2xl border-2 ${ringCls} ${bgThemeCls} overflow-hidden flex items-center justify-center shadow-xl cursor-pointer transition-all duration-200`;
    }

    if (wantsVideo && !isScreenOnlyMode && p.isSelf && p.virtualBg === 'custom' && customVirtualBgDataUrl) {
      tile.style.backgroundImage = `url(${customVirtualBgDataUrl})`;
      tile.style.backgroundSize = 'cover';
      tile.style.backgroundPosition = 'center';
    } else {
      tile.style.backgroundImage = '';
    }

    const vidEl = tile.querySelector('.tile-video');
    const snapEl = tile.querySelector('.tile-snapshot');
    const avatarWrap = tile.querySelector('.tile-avatar-wrap');
    const avatarCircle = tile.querySelector('.tile-avatar-circle');
    const subEl = tile.querySelector('.tile-subtitle');
    const topBadges = tile.querySelector('.tile-top-badges');
    const bottomBar = tile.querySelector('.tile-bottom-bar');

    const stream = p.isSelf ? getLocalDisplayStream() : remoteVideoStreams.get(p.peerId);
    const hasTrack = wantsVideo && !isSelfScreenPreviewSuppressed && stream && hasLiveVideoTrack(stream);
    const peerEntry = p.isSelf ? null : peerRtcMap.get(p.peerId);
    const rtcDecoded = p.isSelf || Boolean(peerEntry && peerEntry.receivingRtcVideo) || (vidEl.videoWidth > 0 && vidEl.readyState >= 2);

    if (isSelfScreenPreviewSuppressed) {
      // İç içe sonsuz ayna penceresini önlemek için paylaşanın kendi ekranında yansımayı gizle
      vidEl.classList.add('hidden');
      if (vidEl.srcObject) vidEl.srcObject = null;
      snapEl.classList.add('hidden');
      avatarWrap.classList.remove('hidden');
    } else if (hasTrack) {
      if (vidEl.srcObject !== stream) {
        vidEl.srcObject = stream;
        vidEl.play().catch(() => {});
      }
      vidEl.style.objectFit = p.isScreenSharing ? 'contain' : 'cover';
      if (rtcDecoded) {
        vidEl.classList.remove('hidden');
        snapEl.classList.add('hidden');
        avatarWrap.classList.add('hidden');
      } else if (!p.isSelf && p.snapshotDataUrl) {
        vidEl.classList.add('hidden');
        snapEl.src = p.snapshotDataUrl;
        snapEl.style.objectFit = p.isScreenSharing ? 'contain' : 'cover';
        snapEl.classList.remove('hidden');
        avatarWrap.classList.add('hidden');
      } else {
        vidEl.classList.remove('hidden');
        snapEl.classList.add('hidden');
        avatarWrap.classList.add('hidden');
      }
    } else if (wantsVideo && !p.isSelf && p.snapshotDataUrl) {
      vidEl.classList.add('hidden');
      snapEl.src = p.snapshotDataUrl;
      snapEl.style.objectFit = p.isScreenSharing ? 'contain' : 'cover';
      snapEl.classList.remove('hidden');
      avatarWrap.classList.add('hidden');
    } else {
      vidEl.classList.add('hidden');
      if (vidEl.srcObject) vidEl.srcObject = null;
      snapEl.classList.add('hidden');
      avatarWrap.classList.remove('hidden');
    }

    const initial = String(p.name || 'K').trim().charAt(0).toUpperCase() || 'K';
    if (isSelfScreenPreviewSuppressed) {
      avatarCircle.className = 'tile-avatar-circle w-20 h-20 sm:w-24 sm:h-24 rounded-3xl bg-emerald-950/90 border-2 border-emerald-400 text-emerald-300 flex items-center justify-center text-3xl sm:text-4xl font-black mb-3 shadow-xl shrink-0 animate-pulse';
      avatarCircle.innerHTML = '<i class="fa-solid fa-display"></i>';
      subEl.className = 'tile-subtitle text-xs sm:text-base font-black text-emerald-300 max-w-md px-3 whitespace-normal leading-relaxed';
      subEl.textContent = 'Ekranınız katılımcılara canlı paylaşılıyor. İç içe görüntü oluşmaması için kendi önizlemeniz gizlendi.';
    } else {
      avatarCircle.className = p.isInstructor
        ? 'tile-avatar-circle w-14 h-14 sm:w-20 sm:h-20 rounded-2xl sm:rounded-3xl bg-indigo-950/90 border-2 border-indigo-400 text-indigo-200 flex items-center justify-center text-xl sm:text-3xl font-black mb-1.5 shadow-xl shrink-0'
        : 'tile-avatar-circle w-12 h-12 sm:w-16 sm:h-16 rounded-2xl sm:rounded-3xl bg-slate-900/90 border-2 border-slate-700 text-slate-200 flex items-center justify-center text-lg sm:text-2xl font-black mb-1.5 shadow-xl shrink-0';
      avatarCircle.textContent = initial;
      subEl.className = `tile-subtitle text-[10.5px] sm:text-xs font-semibold truncate max-w-full px-2 ${p.isSpeaking && p.isMicOn ? 'text-emerald-400' : 'text-slate-400'}`;
      subEl.textContent = p.isSpeaking && p.isMicOn
        ? 'Şu an konuşuyor...'
        : (p.isInstructor ? 'Eğitmen / Moderatör' : 'Katılımcı • Bağlı');
    }

    topBadges.innerHTML = `
      <div class="flex items-center gap-1.5 min-w-0">
        ${p.isInstructor
          ? '<span class="bg-indigo-600/95 text-white text-[10px] font-black px-2 py-0.5 rounded-lg shadow flex items-center gap-1 shrink-0"><i class="fa-solid fa-shield-halved text-[9px]"></i> Eğitmen</span>'
          : '<span class="bg-slate-900/85 text-slate-300 border border-slate-700/80 text-[10px] font-bold px-2 py-0.5 rounded-lg shrink-0">Katılımcı</span>'}
        ${p.isScreenSharing
          ? '<span class="bg-amber-500 text-slate-950 text-[10px] font-black px-2 py-0.5 rounded-lg shadow shrink-0">Ekran</span>'
          : ''}
      </div>
      <div class="flex items-center gap-1.5 shrink-0">
        ${p.isHandRaised
          ? '<span class="bg-amber-500 text-slate-950 text-[10px] font-black px-2 py-0.5 rounded-lg shadow shrink-0">Söz İstiyor</span>'
          : ''}
      </div>
    `;

    bottomBar.innerHTML = `
      <div class="bg-slate-950/90 backdrop-blur-sm border border-slate-800/90 px-2.5 py-1 rounded-xl flex items-center gap-1.5 min-w-0 flex-1 max-w-full overflow-hidden">
        <span class="w-2 h-2 rounded-full ${p.isSpeaking && p.isMicOn ? 'bg-emerald-400 animate-ping' : 'bg-emerald-500'} shrink-0"></span>
        <span class="text-xs font-bold text-white truncate block min-w-0">${escapeHtml(p.name)}${p.isSelf ? ' (Siz)' : ''}</span>
      </div>
      <div class="flex items-center gap-1.5 shrink-0">
        <span class="w-7 h-7 rounded-xl ${p.isMicOn ? 'bg-emerald-600 text-white' : 'bg-slate-900/90 text-rose-400 border border-slate-700'} flex items-center justify-center text-xs shadow shrink-0">
          <i class="fa-solid ${p.isMicOn ? 'fa-microphone' : 'fa-microphone-slash'}"></i>
        </span>
        <span class="w-7 h-7 rounded-xl ${wantsVideo ? 'bg-emerald-600 text-white' : 'bg-slate-900/90 text-slate-400 border border-slate-700'} flex items-center justify-center text-xs shadow shrink-0">
          <i class="fa-solid ${wantsVideo ? 'fa-video' : 'fa-video-slash'}"></i>
        </span>
      </div>
    `;
  });
}

function renderInstructorParticipantsList() {
  const container = document.getElementById('participantListContainer');
  const countBadge = document.getElementById('userCountBadge');
  const emptyMsg = document.getElementById('emptyParticipantMsg');
  if (!container) return;

  const remoteList = Array.from(roomPeers.values());
  if (countBadge) countBadge.textContent = String(remoteList.length);

  // Eski satırları temizle (emptyParticipantMsg hariç)
  Array.from(container.querySelectorAll('div[id^="user-"]')).forEach(el => el.remove());

  if (remoteList.length === 0) {
    if (emptyMsg) emptyMsg.style.display = 'block';
    return;
  }
  if (emptyMsg) emptyMsg.style.display = 'none';

  remoteList.forEach(p => {
    const safeName = String(p.name || 'Katılımcı');
    const initial = safeName.trim().charAt(0).toUpperCase() || 'K';
    const div = document.createElement('div');
    div.id = 'user-' + p.peerId;
    div.className = "bg-slate-900 border border-slate-700/80 p-2.5 rounded-xl flex flex-col gap-2 overflow-hidden";
    div.innerHTML = `
      <div class="flex items-center gap-2 min-w-0 w-full">
        <div class="w-8 h-8 rounded-full ${p.isInstructor ? 'bg-indigo-700 text-white' : 'bg-slate-700 text-slate-200'} flex items-center justify-center font-black text-xs shrink-0">
          ${escapeHtml(initial)}
        </div>
        <div class="min-w-0 flex-1">
          <div class="participant-name-label font-bold text-white text-xs truncate block">${escapeHtml(safeName)}</div>
          <div class="text-[10px] ${p.isMicOn || p.isCamOn ? 'text-emerald-400' : 'text-slate-400'} flex items-center gap-1.5 truncate">
            <span>${p.isInstructor ? 'Moderatör' : 'Katılımcı'}</span>
            ${p.isMicOn ? '<span>• Ses Açık</span>' : ''}
            ${p.isCamOn ? '<span>• Kamera Açık</span>' : ''}
          </div>
        </div>
      </div>
      <div class="grid grid-cols-4 gap-1.5 pt-1.5 border-t border-slate-800/80">
        <button type="button" class="act-mute bg-slate-800 hover:bg-rose-700 ${p.isMicOn ? 'text-emerald-400' : 'text-slate-400'} hover:text-white py-1.5 px-1 rounded-lg border border-slate-700 flex items-center justify-center gap-1 text-[10px] font-bold whitespace-nowrap" title="Sesini Kapat">
          <i class="fa-solid ${p.isMicOn ? 'fa-microphone' : 'fa-microphone-slash'}"></i>
          <span>Ses</span>
        </button>
        <button type="button" class="act-cam bg-slate-800 hover:bg-rose-700 ${p.isCamOn ? 'text-amber-400' : 'text-slate-400'} hover:text-white py-1.5 px-1 rounded-lg border border-slate-700 flex items-center justify-center gap-1 text-[10px] font-bold whitespace-nowrap" title="Kamerasını Kapat">
          <i class="fa-solid ${p.isCamOn ? 'fa-video' : 'fa-video-slash'}"></i>
          <span>Kam.</span>
        </button>
        <button type="button" class="act-speech bg-emerald-600 hover:bg-emerald-500 text-white py-1.5 px-1 rounded-lg text-[10px] font-bold flex items-center justify-center whitespace-nowrap" title="Söz Ver">
          Söz Ver
        </button>
        <button type="button" class="act-kick bg-rose-950 hover:bg-rose-700 text-rose-300 hover:text-white py-1.5 px-1 rounded-lg border border-rose-800 flex items-center justify-center gap-1 text-[10px] font-bold whitespace-nowrap" title="Toplantıdan At">
          <i class="fa-solid fa-user-xmark"></i>
          <span>Çıkar</span>
        </button>
      </div>
    `;
    div.querySelector('.act-mute').addEventListener('click', function() { muteUser(safeName, this, p.peerId); });
    div.querySelector('.act-cam').addEventListener('click', function() { disableUserCam(safeName, this, p.peerId); });
    div.querySelector('.act-speech').addEventListener('click', () => grantSpeech(safeName, p.peerId));
    div.querySelector('.act-kick').addEventListener('click', () => kickParticipant(p.peerId, safeName));
    container.appendChild(div);
  });
}

function openAllParticipantsModal() {
  const modal = document.getElementById('allParticipantsModal');
  if (!modal) return;
  renderAllParticipantsModalList(getAllClassroomParticipantsOrdered());
  modal.classList.remove('hidden');
}

function closeAllParticipantsModal() {
  const modal = document.getElementById('allParticipantsModal');
  if (modal) modal.classList.add('hidden');
}

function renderAllParticipantsModalList(allPeople) {
  const listEl = document.getElementById('allParticipantsModalList');
  const subEl = document.getElementById('allParticipantsSubtitle');
  if (!listEl) return;

  if (subEl) {
    subEl.textContent = `${activeClassCode ? 'Oda Şifresi: ' + activeClassCode + ' • ' : ''}Toplam ${allPeople.length} Kişi Bağlı`;
  }

  listEl.innerHTML = '';
  allPeople.forEach(p => {
    const initial = String(p.name || 'K').trim().charAt(0).toUpperCase() || 'K';
    const row = document.createElement('div');
    row.className = `p-2.5 rounded-2xl border ${p.isSelf ? 'bg-slate-800/90 border-emerald-500/50' : 'bg-slate-950 border-slate-800'} flex items-center justify-between gap-2 overflow-hidden`;
    row.innerHTML = `
      <div class="flex items-center gap-2.5 min-w-0 flex-1">
        <div class="w-9 h-9 rounded-xl ${p.isInstructor ? 'bg-indigo-600 text-white' : 'bg-slate-800 text-slate-200 border border-slate-700'} flex items-center justify-center font-black text-xs shrink-0">
          ${escapeHtml(initial)}
        </div>
        <div class="text-left min-w-0 flex-1">
          <div class="font-black text-white text-xs flex items-center gap-1.5 min-w-0">
            <span class="truncate block min-w-0">${escapeHtml(p.name)}</span>
            ${p.isSelf ? '<span class="bg-emerald-500/20 text-emerald-300 border border-emerald-500/40 text-[9px] px-1.5 py-0.5 rounded font-black shrink-0">Siz</span>' : ''}
            ${p.isInstructor ? '<span class="bg-indigo-600 text-white text-[9px] px-1.5 py-0.5 rounded font-bold shrink-0">Eğitmen</span>' : ''}
          </div>
          <div class="text-[10px] text-slate-400 mt-0.5 truncate">
            ${p.isHandRaised ? 'Söz istiyor • ' : ''}${p.isScreenSharing ? 'Ekran paylaşıyor' : (p.isCamOn ? 'Kamera açık' : 'Bağlı')}
          </div>
        </div>
      </div>
      <div class="flex items-center gap-1.5 shrink-0">
        <span class="w-7 h-7 rounded-lg ${p.isMicOn ? 'bg-emerald-600/20 text-emerald-400 border border-emerald-500/40' : 'bg-slate-900 text-slate-500 border border-slate-800'} flex items-center justify-center text-xs">
          <i class="fa-solid ${p.isMicOn ? 'fa-microphone' : 'fa-microphone-slash'}"></i>
        </span>
        <span class="w-7 h-7 rounded-lg ${p.isCamOn || p.isScreenSharing ? 'bg-emerald-600/20 text-emerald-400 border border-emerald-500/40' : 'bg-slate-900 text-slate-500 border border-slate-800'} flex items-center justify-center text-xs">
          <i class="fa-solid ${p.isCamOn || p.isScreenSharing ? 'fa-video' : 'fa-video-slash'}"></i>
        </span>
      </div>
    `;
    listEl.appendChild(row);
  });
}

// 4. MİKROFON VE KAMERA KONTROLLERİ (CANLI WEBRTC YAYINI & CİHAZ YÖNETİMİ)
let currentSelectedVideoDeviceId = "";
let currentSelectedAudioDeviceId = "";
let rawCameraStream = null;
let localLiveCameraStream = null;
let localLiveAudioStream = null;
let previewTestStream = null;
let isTestingAudioInModal = false;
let webAudioContext = null;
let webAudioAnalyser = null;
let webAudioAnimId = null;
let lastBroadcastSpeakingState = false;

function toggleMicWithPermission() {
  if (isMicOn) {
    stopLocalAudio();
  } else {
    openDeviceConfirmModal('mic');
  }
}

function toggleCamWithPermission() {
  if (isCamOn) {
    stopLocalCamera();
  } else {
    openDeviceConfirmModal('cam');
  }
}

function openDeviceConfirmModal(type) {
  pendingDeviceToActivate = type;
  const modal = document.getElementById('deviceConfirmModal');
  const icon = document.getElementById('deviceModalIcon');
  const title = document.getElementById('deviceModalTitle');
  const desc = document.getElementById('deviceModalDesc');

  if (type === 'mic') {
    icon.className = "fa-solid fa-microphone text-emerald-400";
    title.innerText = "Mikrofonu Açma İzni";
    desc.innerText = "Mikrofonunuzu açmak üzeresiniz. Sesinizin canlı yayında tüm katılımcılara iletilmesini onaylıyor musunuz?";
  } else {
    icon.className = "fa-solid fa-video text-emerald-400";
    title.innerText = "Kamerayı Açma İzni";
    desc.innerText = "Kameranızı açmak üzeresiniz. Görüntünüzün canlı yayında tüm katılımcılara iletilmesini onaylıyor musunuz?";
  }
  modal.classList.remove('hidden');
}

async function closeDeviceConfirmModal(approved) {
  const modal = document.getElementById('deviceConfirmModal');
  modal.classList.add('hidden');

  if (approved) {
    unlockAudioOnUserGesture();
    const target = pendingDeviceToActivate;
    if (target === 'mic') {
      await startLocalAudio();
    } else if (target === 'cam') {
      await startLocalCamera();
    }
  }
  pendingDeviceToActivate = null;
}

// 4.1 CANLI YEREL KAMERA BAŞLATMA VE WEBRTC AKTARIMI
async function startLocalCamera() {
  try {
    stopAllCameraStreams(true);

    const constraints = {
      video: currentSelectedVideoDeviceId
        ? { deviceId: { exact: currentSelectedVideoDeviceId }, width: { ideal: 1280 }, height: { ideal: 720 } }
        : { width: { ideal: 1280 }, height: { ideal: 720 } }
    };

    rawCameraStream = await navigator.mediaDevices.getUserMedia(constraints);
    localLiveCameraStream = rawCameraStream;
    isCamOn = true;

    updateCamUI(true);
    applyVirtualBackgroundToStage(currentVirtualBg);

    if (currentVirtualBg && currentVirtualBg !== 'original') {
      await syncLiveCameraWithVirtualBg();
    } else {
      syncLocalTracksToAllPeers();
    }
    showToast("Kameranız açıldı.");
  } catch (err) {
    console.warn("Kamera başlatma hatası:", err);
    showToast("Kamera açılamadı. Ayarlar menüsünden kameranızı seçebilirsiniz.");
    openMediaDeviceSettingsModal();
  }
}

function stopAllCameraStreams(keepModalPreview = false) {
  if (!keepModalPreview || !isVirtualBgModalOpen()) {
    stopVirtualBgProcessingLoop();
  }
  if (vbgProcessedStream) {
    vbgProcessedStream.getTracks().forEach(t => t.stop());
    vbgProcessedStream = null;
  }
  if (rawCameraStream) {
    rawCameraStream.getTracks().forEach(t => t.stop());
    rawCameraStream = null;
  }
  if (localLiveCameraStream) {
    localLiveCameraStream.getTracks().forEach(t => t.stop());
    localLiveCameraStream = null;
  }
}

function stopLocalCamera() {
  isCamOn = false;
  stopAllCameraStreams(true);
  updateCamUI(false);
  syncLocalTracksToAllPeers();
}

// 4.2 CANLI YEREL MİKROFON VE GERÇEK ZAMANLI SES SEVİYESİ + WEBRTC SES AKTARIMI
async function startLocalAudio() {
  try {
    if (localLiveAudioStream) {
      localLiveAudioStream.getTracks().forEach(t => t.stop());
    }

    const constraints = {
      audio: currentSelectedAudioDeviceId
        ? { deviceId: { exact: currentSelectedAudioDeviceId }, echoCancellation: true, noiseSuppression: true }
        : { echoCancellation: true, noiseSuppression: true }
    };

    localLiveAudioStream = await navigator.mediaDevices.getUserMedia(constraints);
    isMicOn = true;
    startAudioLevelMonitoring(localLiveAudioStream);

    updateMicUI(true);
    syncLocalTracksToAllPeers();
  } catch (err) {
    console.warn("Mikrofon başlatma hatası:", err);
    showToast("Mikrofon açılamadı. Ayarlar butonundan mikrofonunuzu seçebilirsiniz.");
    openMediaDeviceSettingsModal();
  }
}

function teardownRelayAudioCapture() {
  if (relayAudioScriptNode) {
    try {
      relayAudioScriptNode.onaudioprocess = null;
      relayAudioScriptNode.disconnect();
    } catch (e) {}
    relayAudioScriptNode = null;
  }
  if (relayAudioSilentGain) {
    try { relayAudioSilentGain.disconnect(); } catch (e) {}
    relayAudioSilentGain = null;
  }
}

function stopLocalAudio() {
  teardownRelayAudioCapture();
  if (localLiveAudioStream) {
    localLiveAudioStream.getTracks().forEach(t => t.stop());
    localLiveAudioStream = null;
  }

  if (webAudioAnimId) {
    cancelAnimationFrame(webAudioAnimId);
    webAudioAnimId = null;
  }

  isMicOn = false;
  localSpeakingActive = false;
  lastBroadcastSpeakingState = false;
  updateMicUI(false);

  syncLocalTracksToAllPeers();
}

function startAudioLevelMonitoring(stream) {
  try {
    if (webAudioAnimId) {
      cancelAnimationFrame(webAudioAnimId);
      webAudioAnimId = null;
    }
    if (!webAudioContext) {
      webAudioContext = new (window.AudioContext || window.webkitAudioContext)();
    }
    if (webAudioContext.state === 'suspended') {
      webAudioContext.resume();
    }

    const source = webAudioContext.createMediaStreamSource(stream);
    webAudioAnalyser = webAudioContext.createAnalyser();
    webAudioAnalyser.fftSize = 256;
    source.connect(webAudioAnalyser);

    // 4G / CGNAT Ses Rölesi Yakalayıcısı (Sadece gerçek mikrofon açıkken ve bir katılımcı WebRTC UDP kuramamışken aktifleşir)
    teardownRelayAudioCapture();
    if (!isTestingAudioInModal && typeof webAudioContext.createScriptProcessor === 'function') {
      try {
        const targetRate = 8000;
        const inRate = webAudioContext.sampleRate || 48000;
        const ratio = inRate / targetRate;
        const chunkTargetSamples = 2000; // 250ms @ 8kHz = 2 KB μ-law
        let downBuf = new Float32Array(chunkTargetSamples);
        let downCount = 0;
        let readOffset = 0;
        let voiceHangoverChunks = 0;

        relayAudioScriptNode = webAudioContext.createScriptProcessor(4096, 1, 1);
        relayAudioSilentGain = webAudioContext.createGain();
        relayAudioSilentGain.gain.value = 0;

        relayAudioScriptNode.onaudioprocess = (audioEv) => {
          if (!isMicOn || isTestingAudioInModal || !hasJoinedMeeting || !anyPeerNeedsAudioRelay()) {
            downCount = 0;
            readOffset = 0;
            return;
          }
          const input = audioEv.inputBuffer.getChannelData(0);
          const inLen = input.length;
          let idx = readOffset;
          while (idx < inLen) {
            const startIdx = Math.floor(idx);
            const endIdx = Math.min(inLen, Math.max(startIdx + 1, Math.floor(idx + ratio)));
            let acc = 0;
            for (let k = startIdx; k < endIdx; k++) acc += input[k];
            downBuf[downCount++] = acc / (endIdx - startIdx);

            if (downCount >= chunkTargetSamples) {
              let sumSq = 0;
              for (let m = 0; m < chunkTargetSamples; m++) {
                sumSq += downBuf[m] * downBuf[m];
              }
              const rms = Math.sqrt(sumSq / chunkTargetSamples);
              if (rms > 0.0055) {
                voiceHangoverChunks = 5; // Konuşma bitiminde 1.25 sn kuyruk koru
              }
              if (voiceHangoverChunks > 0) {
                voiceHangoverChunks--;
                let bin = '';
                for (let m = 0; m < chunkTargetSamples; m++) {
                  bin += String.fromCharCode(encodeMuLawSample(downBuf[m]));
                }
                publishRoomBroadcast({
                  action: 'LIVE_AUDIO_CHUNK',
                  sr: targetRate,
                  seq: ++relayAudioSeq,
                  u8: btoa(bin)
                });
              }
              downCount = 0;
            }
            idx += ratio;
          }
          readOffset = idx - inLen;
        };

        source.connect(relayAudioScriptNode);
        relayAudioScriptNode.connect(relayAudioSilentGain);
        relayAudioSilentGain.connect(webAudioContext.destination);
      } catch (e) {
        console.warn("Relay audio capture init error:", e);
      }
    }

    const dataArr = new Uint8Array(webAudioAnalyser.frequencyBinCount);

    function renderAudioLevel() {
      if (!isMicOn && !isTestingAudioInModal) return;
      webAudioAnalyser.getByteFrequencyData(dataArr);
      let sum = 0;
      for (let i = 0; i < dataArr.length; i++) {
        sum += dataArr[i];
      }
      const avg = sum / dataArr.length;
      const levelPercent = Math.min(100, Math.round((avg / 128) * 100));

      const modalBar = document.getElementById('modalAudioMeterBar');
      const modalStatus = document.getElementById('modalAudioMeterStatus');
      if (modalBar) modalBar.style.width = levelPercent + '%';
      if (modalStatus) {
        modalStatus.innerText = levelPercent > 8 ? `Ses algılanıyor (${levelPercent}%) 🎙️` : "Konuşarak test ediniz...";
      }

      if (isMicOn && !isTestingAudioInModal) {
        const nowSpeaking = levelPercent > 8;
        localSpeakingActive = nowSpeaking;
        if (nowSpeaking) {
          setSpeakingState(currentUserName + " (Siz)", true);
        } else if (lastBroadcastSpeakingState) {
          setSpeakingState("Dinleniyor...", false);
        }

        if (nowSpeaking !== lastBroadcastSpeakingState) {
          lastBroadcastSpeakingState = nowSpeaking;
          publishRoomBroadcast({ action: 'SPEAKING_UPDATE', isSpeaking: nowSpeaking });
          renderClassroomPresenceUI();
        }
      }

      webAudioAnimId = requestAnimationFrame(renderAudioLevel);
    }
    renderAudioLevel();
  } catch (e) {
    console.warn("Audio monitoring error:", e);
  }
}

// 4.3 GELİŞMİŞ DONANIM AYARLARI MODALI (KAMERA & MİKROFON SEÇİMİ)
function openJitsiDeviceSelection() {
  openMediaDeviceSettingsModal();
}

async function openMediaDeviceSettingsModal() {
  const modal = document.getElementById('deviceSettingsModal');
  if (modal) modal.classList.remove('hidden');
  isTestingAudioInModal = true;
  await populateMediaDeviceOptions();
  await startDeviceTestPreview();
}

function closeMediaDeviceSettingsModal() {
  const modal = document.getElementById('deviceSettingsModal');
  if (modal) modal.classList.add('hidden');
  isTestingAudioInModal = false;

  if (previewTestStream) {
    previewTestStream.getTracks().forEach(t => t.stop());
    previewTestStream = null;
  }
  const prevVideo = document.getElementById('modalLivePreviewVideo');
  if (prevVideo) prevVideo.srcObject = null;

  if (isMicOn && localLiveAudioStream && localLiveAudioStream.active) {
    startAudioLevelMonitoring(localLiveAudioStream);
  }
}

async function populateMediaDeviceOptions() {
  const videoSelect = document.getElementById('modalVideoSource');
  const audioSelect = document.getElementById('modalAudioSource');
  if (!videoSelect || !audioSelect) return;

  videoSelect.innerHTML = '<option value="">Cihazlar taranıyor...</option>';
  audioSelect.innerHTML = '<option value="">Cihazlar taranıyor...</option>';

  try {
    if (navigator.mediaDevices && navigator.mediaDevices.getUserMedia && !isCamOn && !isMicOn) {
      try {
        const probe = await navigator.mediaDevices.getUserMedia({ video: true, audio: true });
        probe.getTracks().forEach(t => t.stop());
      } catch(e){}
    }

    const devices = await navigator.mediaDevices.enumerateDevices();
    videoSelect.innerHTML = '';
    audioSelect.innerHTML = '';

    let vCount = 0;
    let aCount = 0;

    devices.forEach(dev => {
      if (dev.kind === 'videoinput') {
        vCount++;
        const opt = document.createElement('option');
        opt.value = dev.deviceId;
        let label = dev.label || `Kamera ${vCount}`;
        if (label.toLowerCase().includes('phone') || label.toLowerCase().includes('telefon') || label.toLowerCase().includes('virtual')) {
          label = `📱 ${label} (Telefon / Sanal)`;
        } else {
          label = `📷 ${label}`;
        }
        opt.text = label;
        if (dev.deviceId === currentSelectedVideoDeviceId) opt.selected = true;
        videoSelect.appendChild(opt);
      } else if (dev.kind === 'audioinput') {
        aCount++;
        const opt = document.createElement('option');
        opt.value = dev.deviceId;
        opt.text = `🎤 ${dev.label || `Mikrofon ${aCount}`}`;
        if (dev.deviceId === currentSelectedAudioDeviceId) opt.selected = true;
        audioSelect.appendChild(opt);
      }
    });

    if (vCount === 0) {
      videoSelect.innerHTML = '<option value="">Kamera bulunamadı</option>';
    }
    if (aCount === 0) {
      audioSelect.innerHTML = '<option value="">Mikrofon bulunamadı</option>';
    }
  } catch (err) {
    console.error("Cihaz tarama hatası:", err);
  }
}

async function startDeviceTestPreview() {
  if (previewTestStream) {
    previewTestStream.getTracks().forEach(t => t.stop());
    previewTestStream = null;
  }

  const videoSelect = document.getElementById('modalVideoSource');
  const audioSelect = document.getElementById('modalAudioSource');
  const vId = videoSelect ? videoSelect.value : "";
  const aId = audioSelect ? audioSelect.value : "";

  const constraints = {
    video: vId ? { deviceId: { exact: vId } } : true,
    audio: aId ? { deviceId: { exact: aId } } : true
  };

  try {
    previewTestStream = await navigator.mediaDevices.getUserMedia(constraints);
    const prevVideo = document.getElementById('modalLivePreviewVideo');
    if (prevVideo) {
      prevVideo.srcObject = previewTestStream;
      prevVideo.play().catch(()=>{});
    }
    startAudioLevelMonitoring(previewTestStream);
  } catch (err) {
    console.warn("Önizleme başlatılamadı:", err);
  }
}

async function applySelectedMediaDevices() {
  const videoSelect = document.getElementById('modalVideoSource');
  const audioSelect = document.getElementById('modalAudioSource');

  if (videoSelect && videoSelect.value) {
    currentSelectedVideoDeviceId = videoSelect.value;
  }
  if (audioSelect && audioSelect.value) {
    currentSelectedAudioDeviceId = audioSelect.value;
  }

  closeMediaDeviceSettingsModal();

  if (isCamOn) {
    await startLocalCamera();
  }
  if (isMicOn) {
    await startLocalAudio();
  }

  showToast("Kamera ve mikrofon seçiminiz başarıyla kaydedildi!");
}

// 4.3 KAMERA ARKA PLAN MOTORU
let currentVirtualBg = localStorage.getItem('afet_virtual_bg') || 'original';
let customVirtualBgDataUrl = localStorage.getItem('afet_custom_vbg') || '';
let selectedTempVirtualBg = currentVirtualBg;
let virtualBgTestStream = null;

let selfieSegmenter = null;
let vbgInitPromise = null;
let vbgSegmenterFailed = false;
let vbgSourceVideo = null;
let vbgOutputCanvas = null;
let vbgProcessedStream = null;
let vbgBlurDownCanvasA = null;
let vbgBlurDownCanvasB = null;
let vbgPumpTimer = null;
let vbgLoopActive = false;
let vbgBusy = false;
let vbgCanvasFilterSupported = null;
let customVirtualBgImageEl = null;
const vbgScenicCache = new Map(); // `${themeKey}_${w}x${h}` -> HTMLCanvasElement

const MEDIAPIPE_SELFIE_CDNS = [
  'https://cdn.jsdelivr.net/npm/@mediapipe/selfie_segmentation@0.1.1675465747/',
  'https://unpkg.com/@mediapipe/selfie_segmentation@0.1.1675465747/'
];

const VIRTUAL_BG_THEMES = {
  original: { name: 'Doğal Kamera', icon: 'fa-camera' },
  blur: { name: 'Bulanık Oda', icon: 'fa-eye-slash' },
  kizilay: { name: 'Kızılay Kriz Masası', icon: 'fa-tower-broadcast', src: 'backgrounds/kizilay.jpg' },
  classroom: { name: 'Eğitim Amfisi', icon: 'fa-graduation-cap', src: 'backgrounds/classroom.jpg' },
  library: { name: 'Tıp Kütüphanesi', icon: 'fa-book-medical', src: 'backgrounds/library.jpg' },
  sahra: { name: 'Sahra Çadırı', icon: 'fa-tent', src: 'backgrounds/sahra.jpg' },
  firstaid: { name: 'İlk Yardım Salonu', icon: 'fa-kit-medical', src: 'backgrounds/firstaid.jpg' },
  studio: { name: 'Modern Çalışma', icon: 'fa-house-laptop', src: 'backgrounds/studio.jpg' },
  custom: { name: 'Özel Görsel', icon: 'fa-image' }
};

const vbgPresetImagesMap = new Map(); // themeKey -> HTMLImageElement

function preloadPresetBackgrounds() {
  Object.entries(VIRTUAL_BG_THEMES).forEach(([key, meta]) => {
    if (!meta.src || vbgPresetImagesMap.has(key)) return;
    const img = new Image();
    img.decoding = 'async';
    img.onload = () => {
      Array.from(vbgScenicCache.keys()).forEach(ck => {
        if (ck.startsWith(key + '_')) vbgScenicCache.delete(ck);
      });
    };
    img.src = meta.src;
    vbgPresetImagesMap.set(key, img);
  });
}

function isVirtualBgModalOpen() {
  const m = document.getElementById('virtualBgModal');
  return Boolean(m && !m.classList.contains('hidden'));
}

function refreshCustomVirtualBgAsset() {
  const thumb = document.getElementById('customVirtualBgThumb');
  const icon = document.getElementById('customVirtualBgIcon');
  const sub = document.getElementById('customVirtualBgSubLabel');
  if (customVirtualBgDataUrl) {
    const img = new Image();
    img.onload = () => { customVirtualBgImageEl = img; };
    img.src = customVirtualBgDataUrl;
    if (thumb) { thumb.src = customVirtualBgDataUrl; thumb.classList.remove('hidden'); }
    if (icon) icon.classList.add('hidden');
    if (sub) sub.textContent = 'Yüklü resminizi seçmek için buraya dokunun veya değiştirin';
  } else {
    customVirtualBgImageEl = null;
    if (thumb) thumb.classList.add('hidden');
    if (icon) icon.classList.remove('hidden');
    if (sub) sub.textContent = 'Galerinizden veya bilgisayarınızdan resim seçin';
  }
}

function supportsCanvasFilterBlur() {
  if (vbgCanvasFilterSupported !== null) return vbgCanvasFilterSupported;
  try {
    const c = document.createElement('canvas');
    c.width = 8;
    c.height = 8;
    const x = c.getContext('2d');
    if (typeof x.filter !== 'string') {
      vbgCanvasFilterSupported = false;
      return false;
    }
    x.filter = 'blur(2px)';
    x.fillStyle = '#ffffff';
    x.fillRect(3, 3, 2, 2);
    // Bazı eski WebKit sürümlerinde filter string olsa da piksel yayılmaz; komşu piksel alfa kontrolü
    const neighborAlpha = x.getImageData(1, 3, 1, 1).data[3];
    vbgCanvasFilterSupported = neighborAlpha > 0;
  } catch (e) {
    vbgCanvasFilterSupported = false;
  }
  return vbgCanvasFilterSupported;
}

function loadExternalScriptWithFallback(urls) {
  return new Promise((resolve, reject) => {
    let idx = 0;
    const tryNext = () => {
      if (idx >= urls.length) {
        reject(new Error('MediaPipe script yüklenemedi'));
        return;
      }
      const base = urls[idx++];
      const s = document.createElement('script');
      s.src = base + 'selfie_segmentation.js';
      s.crossOrigin = 'anonymous';
      s.onload = () => resolve(base);
      s.onerror = () => {
        s.remove();
        tryNext();
      };
      document.head.appendChild(s);
    };
    tryNext();
  });
}

async function ensureSelfieSegmenterReady() {
  if (selfieSegmenter) return selfieSegmenter;
  if (vbgSegmenterFailed) return null;
  if (vbgInitPromise) return vbgInitPromise;

  vbgInitPromise = (async () => {
    try {
      let activeBase = MEDIAPIPE_SELFIE_CDNS[0];
      if (typeof window.SelfieSegmentation !== 'function') {
        activeBase = await loadExternalScriptWithFallback(MEDIAPIPE_SELFIE_CDNS);
      }
      const seg = new window.SelfieSegmentation({
        locateFile: (file) => activeBase + file
      });
      seg.setOptions({ modelSelection: 1 });
      seg.onResults(handleSelfieSegmentationResults);
      if (typeof seg.initialize === 'function') {
        await seg.initialize();
      }
      selfieSegmenter = seg;
      return seg;
    } catch (err) {
      console.warn('MediaPipe SelfieSegmentation başlatılamadı:', err);
      vbgSegmenterFailed = true;
      return null;
    } finally {
      vbgInitPromise = null;
    }
  })();
  return vbgInitPromise;
}

function ensureVbgElements() {
  if (!vbgSourceVideo) {
    vbgSourceVideo = document.createElement('video');
    vbgSourceVideo.autoplay = true;
    vbgSourceVideo.playsInline = true;
    vbgSourceVideo.muted = true;
    vbgSourceVideo.setAttribute('playsinline', '');
    vbgSourceVideo.style.cssText = 'position:fixed;width:2px;height:2px;opacity:0;pointer-events:none;left:-9999px;top:0;';
    document.body.appendChild(vbgSourceVideo);
  }
  if (!vbgOutputCanvas) {
    vbgOutputCanvas = document.createElement('canvas');
    vbgOutputCanvas.width = 640;
    vbgOutputCanvas.height = 360;
  }
}

function getTargetVbgDimensions(vid) {
  const vw = (vid && vid.videoWidth) ? vid.videoWidth : 640;
  const vh = (vid && vid.videoHeight) ? vid.videoHeight : 360;
  const maxDim = 640;
  const scale = Math.min(1, maxDim / Math.max(vw, vh));
  return {
    w: Math.max(160, Math.round((vw * scale) / 2) * 2),
    h: Math.max(120, Math.round((vh * scale) / 2) * 2)
  };
}

// Hazır Arka Plan Sahneleri (Önbellekli)
function getOrBuildScenicThemeCanvas(themeKey, w, h) {
  preloadPresetBackgrounds();
  const cacheKey = `${themeKey}_${w}x${h}`;
  if (vbgScenicCache.has(cacheKey)) return vbgScenicCache.get(cacheKey);
  if (vbgScenicCache.size > 20) vbgScenicCache.clear();

  const presetImg = vbgPresetImagesMap.get(themeKey);
  const c = document.createElement('canvas');
  c.width = w;
  c.height = h;
  const ctx = c.getContext('2d');

  if (presetImg && presetImg.complete && presetImg.naturalWidth > 0) {
    drawImageCover(ctx, presetImg, w, h);
    vbgScenicCache.set(cacheKey, c);
    return c;
  }

  // Görsel yüklenene kadarki birkaç milisaniyede yumuşak koyu zemin göster (önbelleğe alınmaz, resim yüklenince anında gerçek fotoğraf devreye girer)
  const fallbackGrad = ctx.createLinearGradient(0, 0, w, h);
  fallbackGrad.addColorStop(0, '#0f172a');
  fallbackGrad.addColorStop(1, '#020617');
  ctx.fillStyle = fallbackGrad;
  ctx.fillRect(0, 0, w, h);
  return c;
}

function drawBlurredSourceImage(ctx, w, h, sourceImg) {
  if (supportsCanvasFilterBlur()) {
    ctx.save();
    ctx.filter = 'blur(15px)';
    ctx.drawImage(sourceImg, -18, -18, w + 36, h + 36);
    ctx.restore();
    return;
  }
  // iOS / Safari donanım hızlandırmalı çift kademeli bulanıklaştırma yedeği
  if (!vbgBlurDownCanvasA) {
    vbgBlurDownCanvasA = document.createElement('canvas');
    vbgBlurDownCanvasB = document.createElement('canvas');
  }
  const w1 = Math.max(24, Math.round(w / 7));
  const h1 = Math.max(18, Math.round(h / 7));
  const w2 = Math.max(14, Math.round(w / 16));
  const h2 = Math.max(10, Math.round(h / 16));
  vbgBlurDownCanvasA.width = w1; vbgBlurDownCanvasA.height = h1;
  vbgBlurDownCanvasB.width = w2; vbgBlurDownCanvasB.height = h2;
  const ctxA = vbgBlurDownCanvasA.getContext('2d');
  const ctxB = vbgBlurDownCanvasB.getContext('2d');
  ctxA.imageSmoothingEnabled = true;
  ctxB.imageSmoothingEnabled = true;
  ctxA.drawImage(sourceImg, 0, 0, w1, h1);
  ctxB.drawImage(vbgBlurDownCanvasA, 0, 0, w2, h2);
  ctx.imageSmoothingEnabled = true;
  ctx.drawImage(vbgBlurDownCanvasB, 0, 0, w, h);
}

function drawImageCover(ctx, img, w, h) {
  const iw = img.naturalWidth || img.videoWidth || img.width || w;
  const ih = img.naturalHeight || img.videoHeight || img.height || h;
  const scale = Math.max(w / iw, h / ih);
  const dw = iw * scale;
  const dh = ih * scale;
  const dx = (w - dw) * 0.5;
  const dy = (h - dh) * 0.5;
  ctx.drawImage(img, dx, dy, dw, dh);
}

function drawVirtualBgScene(ctx, w, h, themeKey, sourceImg) {
  if (themeKey === 'blur') {
    drawBlurredSourceImage(ctx, w, h, sourceImg);
    return;
  }
  if (themeKey === 'custom') {
    if (customVirtualBgImageEl && customVirtualBgImageEl.complete && customVirtualBgImageEl.naturalWidth > 0) {
      drawImageCover(ctx, customVirtualBgImageEl, w, h);
    } else {
      ctx.drawImage(getOrBuildScenicThemeCanvas('classroom', w, h), 0, 0, w, h);
    }
    return;
  }
  const scenic = getOrBuildScenicThemeCanvas(themeKey, w, h);
  ctx.drawImage(scenic, 0, 0, w, h);
}

function compositePersonOverVirtualBg(targetCanvas, results, themeKey, w, h) {
  if (!targetCanvas || !results || !results.image || !results.segmentationMask) return;
  if (targetCanvas.width !== w || targetCanvas.height !== h) {
    targetCanvas.width = w;
    targetCanvas.height = h;
  }
  const ctx = targetCanvas.getContext('2d');
  ctx.save();
  ctx.clearRect(0, 0, w, h);

  // 1. Önce insan maskesini yumuşak kenarlarla çiz
  if (supportsCanvasFilterBlur()) {
    ctx.filter = 'blur(2.2px)';
  }
  ctx.drawImage(results.segmentationMask, 0, 0, w, h);
  ctx.filter = 'none';

  // 2. Maskenin olduğu piksellerde yalnızca canlı insan görüntüsünü tut (Arka plan kesilir)
  ctx.globalCompositeOperation = 'source-in';
  ctx.drawImage(results.image, 0, 0, w, h);

  // 3. Seçilen sanal arka planı kesilen insanın tam arkasına yerleştir
  ctx.globalCompositeOperation = 'destination-over';
  drawVirtualBgScene(ctx, w, h, themeKey, results.image);

  ctx.restore();
}

function handleSelfieSegmentationResults(results) {
  if (!results || !results.image || !results.segmentationMask) return;
  ensureVbgElements();
  const { w, h } = getTargetVbgDimensions(vbgSourceVideo);

  const needLiveOutput = isCamOn && currentVirtualBg && currentVirtualBg !== 'original';
  if (needLiveOutput) {
    compositePersonOverVirtualBg(vbgOutputCanvas, results, currentVirtualBg, w, h);
  }

  if (isVirtualBgModalOpen()) {
    const prevCanvas = document.getElementById('virtualBgPreviewCanvas');
    const prevVid = document.getElementById('virtualBgPreviewVideo');
    if (prevCanvas && prevVid) {
      if (!selectedTempVirtualBg || selectedTempVirtualBg === 'original') {
        prevCanvas.classList.add('hidden');
        prevVid.classList.remove('hidden');
      } else {
        if (needLiveOutput && selectedTempVirtualBg === currentVirtualBg) {
          if (prevCanvas.width !== w || prevCanvas.height !== h) {
            prevCanvas.width = w;
            prevCanvas.height = h;
          }
          prevCanvas.getContext('2d').drawImage(vbgOutputCanvas, 0, 0, w, h);
        } else {
          compositePersonOverVirtualBg(prevCanvas, results, selectedTempVirtualBg, w, h);
        }
        prevCanvas.classList.remove('hidden');
        prevVid.classList.add('hidden');
      }
    }
  }
}

function stopVirtualBgProcessingLoop() {
  vbgLoopActive = false;
  if (vbgPumpTimer) {
    clearTimeout(vbgPumpTimer);
    vbgPumpTimer = null;
  }
}

async function ensureVirtualBgPumpRunning(activeInputStream) {
  ensureVbgElements();
  if (activeInputStream && vbgSourceVideo.srcObject !== activeInputStream) {
    vbgSourceVideo.srcObject = activeInputStream;
    try { await vbgSourceVideo.play(); } catch (e) {}
  }

  const seg = await ensureSelfieSegmenterReady();
  if (!seg) return false;

  if (vbgLoopActive) return true;
  vbgLoopActive = true;

  const pumpNext = () => {
    if (!vbgLoopActive) return;
    const needLive = isCamOn && currentVirtualBg && currentVirtualBg !== 'original';
    const needModal = isVirtualBgModalOpen() && selectedTempVirtualBg && selectedTempVirtualBg !== 'original';
    if (!needLive && !needModal) {
      stopVirtualBgProcessingLoop();
      return;
    }

    if (!vbgBusy && vbgSourceVideo && vbgSourceVideo.readyState >= 2 && vbgSourceVideo.videoWidth > 0 && selfieSegmenter) {
      vbgBusy = true;
      selfieSegmenter.send({ image: vbgSourceVideo })
        .catch(() => {})
        .finally(() => { vbgBusy = false; });
    }

    const delayMs = document.visibilityState === 'hidden' ? 120 : 42; // ~24 FPS (arka planda da durmaz)
    vbgPumpTimer = setTimeout(pumpNext, delayMs);
  };
  pumpNext();
  return true;
}

async function syncLiveCameraWithVirtualBg() {
  if (!isCamOn || !rawCameraStream) return;

  if (!currentVirtualBg || currentVirtualBg === 'original') {
    localLiveCameraStream = rawCameraStream;
    if (!isVirtualBgModalOpen()) {
      stopVirtualBgProcessingLoop();
    }
    if (vbgProcessedStream) {
      vbgProcessedStream.getTracks().forEach(t => t.stop());
      vbgProcessedStream = null;
    }
    syncLocalTracksToAllPeers();
    return;
  }

  ensureVbgElements();
  if (vbgSourceVideo.srcObject !== rawCameraStream) {
    vbgSourceVideo.srcObject = rawCameraStream;
    try { await vbgSourceVideo.play(); } catch (e) {}
  }

  // İlk video karesi boyutlarını bekle (en fazla 600ms)
  let waitTries = 0;
  while (vbgSourceVideo.videoWidth === 0 && waitTries < 12) {
    await new Promise(r => setTimeout(r, 50));
    waitTries++;
  }

  const { w, h } = getTargetVbgDimensions(vbgSourceVideo);
  if (vbgOutputCanvas.width !== w || vbgOutputCanvas.height !== h) {
    vbgOutputCanvas.width = w;
    vbgOutputCanvas.height = h;
  }
  // İlk kare boş kalmasın diye sahneyi çiz
  const initCtx = vbgOutputCanvas.getContext('2d');
  drawVirtualBgScene(initCtx, w, h, currentVirtualBg, vbgSourceVideo.videoWidth > 0 ? vbgSourceVideo : vbgOutputCanvas);

  const ok = await ensureVirtualBgPumpRunning(rawCameraStream);
  if (!ok || !_nativeCanvasCaptureStream) {
    localLiveCameraStream = rawCameraStream;
    syncLocalTracksToAllPeers();
    return;
  }

  if (!vbgProcessedStream || !vbgProcessedStream.active || vbgProcessedStream.getVideoTracks().length === 0 || vbgProcessedStream.getVideoTracks()[0].readyState !== 'live') {
    vbgProcessedStream = captureInternalVbgCanvasStream(vbgOutputCanvas, 24);
  }
  localLiveCameraStream = vbgProcessedStream;
  syncLocalTracksToAllPeers();
}

async function openVirtualBgModal() {
  refreshCustomVirtualBgAsset();
  selectedTempVirtualBg = currentVirtualBg;
  document.getElementById('virtualBgModal').classList.remove('hidden');

  const previewVid = document.getElementById('virtualBgPreviewVideo');
  let streamForPreview = (rawCameraStream && rawCameraStream.active) ? rawCameraStream : null;

  if (!streamForPreview) {
    try {
      const constraints = {
        video: currentSelectedVideoDeviceId ? { deviceId: { exact: currentSelectedVideoDeviceId } } : true
      };
      virtualBgTestStream = await navigator.mediaDevices.getUserMedia(constraints);
      streamForPreview = virtualBgTestStream;
    } catch (e) {
      console.warn("Önizleme kamera akışı başlatılamadı:", e);
    }
  }

  if (previewVid && streamForPreview) {
    previewVid.srcObject = streamForPreview;
    previewVid.play().catch(() => {});
  }

  selectVirtualBackground(currentVirtualBg);
  if (streamForPreview) {
    ensureVirtualBgPumpRunning(streamForPreview);
  }
}

function closeVirtualBgModal() {
  document.getElementById('virtualBgModal').classList.add('hidden');
  const previewVid = document.getElementById('virtualBgPreviewVideo');
  if (previewVid) previewVid.srcObject = null;
  if (virtualBgTestStream) {
    virtualBgTestStream.getTracks().forEach(t => t.stop());
    virtualBgTestStream = null;
  }
  if (isCamOn && rawCameraStream && currentVirtualBg && currentVirtualBg !== 'original') {
    ensureVirtualBgPumpRunning(rawCameraStream);
  } else {
    stopVirtualBgProcessingLoop();
  }
}

function handleCustomVirtualBgUpload(event) {
  const file = event.target.files && event.target.files[0];
  if (!file) return;
  const reader = new FileReader();
  reader.onload = () => {
    const tmpImg = new Image();
    tmpImg.onload = () => {
      // Yüksek çözünürlüklü galeri fotoğraflarını 1280px'e optimize et (localStorage kotasını aşmaz ve 60fps çizilir)
      const maxDim = 1280;
      const scale = Math.min(1, maxDim / Math.max(tmpImg.naturalWidth || 1, tmpImg.naturalHeight || 1));
      const cw = Math.max(64, Math.round(tmpImg.naturalWidth * scale));
      const ch = Math.max(64, Math.round(tmpImg.naturalHeight * scale));
      const compCanvas = document.createElement('canvas');
      compCanvas.width = cw;
      compCanvas.height = ch;
      compCanvas.getContext('2d').drawImage(tmpImg, 0, 0, cw, ch);
      customVirtualBgDataUrl = compCanvas.toDataURL('image/jpeg', 0.84);
      try { localStorage.setItem('afet_custom_vbg', customVirtualBgDataUrl); } catch (e) {}
      refreshCustomVirtualBgAsset();
      selectVirtualBackground('custom');
      showToast("Özel arka plan görseliniz yüklendi ve canlı önizlemeye uygulandı!");
    };
    tmpImg.src = String(reader.result || '');
  };
  reader.readAsDataURL(file);
  event.target.value = '';
}

function selectVirtualBackground(themeKey) {
  if (!VIRTUAL_BG_THEMES[themeKey]) themeKey = 'original';
  selectedTempVirtualBg = themeKey;

  Object.keys(VIRTUAL_BG_THEMES).forEach(k => {
    const btn = document.getElementById(`bgOpt-${k}`);
    if (!btn) return;
    if (k === 'custom') {
      btn.className = (k === themeKey)
        ? "mb-4 p-2.5 bg-slate-900 rounded-2xl border-2 border-indigo-500 ring-2 ring-indigo-400/50 flex items-center justify-between gap-2.5 cursor-pointer transition shadow-lg"
        : "mb-4 p-2.5 bg-slate-950 hover:bg-slate-900 rounded-2xl border-2 border-slate-800 flex items-center justify-between gap-2.5 cursor-pointer transition";
    } else if (k === themeKey) {
      btn.className = "bg-slate-900 border-2 border-indigo-500 ring-2 ring-indigo-400/50 p-2 rounded-2xl flex flex-col items-center text-center transition active:scale-95 shadow-lg";
    } else {
      btn.className = "bg-slate-950 hover:bg-slate-800 border-2 border-slate-700/80 p-2 rounded-2xl flex flex-col items-center text-center transition active:scale-95 group";
    }
  });

  const previewBackdrop = document.getElementById('virtualBgPreviewBackdrop');
  const previewVid = document.getElementById('virtualBgPreviewVideo');
  const previewCanvas = document.getElementById('virtualBgPreviewCanvas');

  if (previewBackdrop) {
    if (themeKey === 'custom' && customVirtualBgDataUrl) {
      previewBackdrop.className = 'absolute inset-0 z-0 bg-cover bg-center';
      previewBackdrop.style.backgroundImage = `url(${customVirtualBgDataUrl})`;
    } else {
      previewBackdrop.style.backgroundImage = '';
      previewBackdrop.className = `absolute inset-0 z-0 bg-theme-${themeKey}`;
    }
  }

  if (themeKey === 'original') {
    if (previewCanvas) previewCanvas.classList.add('hidden');
    if (previewVid) previewVid.classList.remove('hidden');
  } else {
    const activeStream = (rawCameraStream && rawCameraStream.active) ? rawCameraStream : virtualBgTestStream;
    if (activeStream && isVirtualBgModalOpen()) {
      ensureVirtualBgPumpRunning(activeStream);
    }
  }
}

async function applySelectedVirtualBackground() {
  currentVirtualBg = selectedTempVirtualBg || 'original';
  localStorage.setItem('afet_virtual_bg', currentVirtualBg);
  applyVirtualBackgroundToStage(currentVirtualBg);
  closeVirtualBgModal();
  if (isCamOn && rawCameraStream) {
    await syncLiveCameraWithVirtualBg();
  } else {
    publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() });
    renderClassroomPresenceUI();
  }
  showToast("Arka plan uygulandı.");
}

function applyVirtualBackgroundToStage(themeKey) {
  if (!VIRTUAL_BG_THEMES[themeKey]) themeKey = 'original';
  const deskLabel = document.getElementById('deskBgThemeCurrentLabel');
  if (deskLabel) {
    deskLabel.innerText = VIRTUAL_BG_THEMES[themeKey].name;
  }
  renderClassroomPresenceUI();
}

// 4.4 DERSİ BİTİR VE OTURUMU SIFIRLA İŞLEMLERİ (SADECE EĞİTMEN MASASI)
function requestEndLessonModal() {
  const modal = document.getElementById('endLessonConfirmModal');
  if (modal) modal.classList.remove('hidden');
}

function closeEndLessonModal() {
  const modal = document.getElementById('endLessonConfirmModal');
  if (modal) modal.classList.add('hidden');
}

function promptResetSession() {
  if (getPortalRole() !== 'instructor') return;
  openPasswordModal("Yerel Oturum Önbelleğini Sıfırla", "Bu cihazdaki geçici oturum önbelleğini temizlemek için eğitmen şifrenizi giriniz (Diğer aktif canlı yayınlar etkilenmez):", () => {
    try {
      sessionStorage.clear();
      localStorage.removeItem('afet_active_class_code');
      localStorage.removeItem('afet_global_active_session');
    } catch (e) {}
    activeClassCode = "";
    isClassCodeCreated = false;
    window.location.href = window.location.origin + window.location.pathname;
  });
}

function confirmAndEndLesson() {
  if (getPortalRole() !== 'instructor') return;
  const endedCode = activeClassCode || readLocalStoredActiveSession();
  closeEndLessonModal();
  showToast("Ders sonlandırılıyor, yalnızca bu yayın kapatılıyor...");

  stopAllCameraStreams(false);
  if (localLiveAudioStream) {
    localLiveAudioStream.getTracks().forEach(t => t.stop());
    localLiveAudioStream = null;
  }
  if (localScreenStream) {
    localScreenStream.getTracks().forEach(t => t.stop());
    localScreenStream = null;
  }
  if (previewTestStream) {
    previewTestStream.getTracks().forEach(t => t.stop());
    previewTestStream = null;
  }

  if (isInstructor && isRoomBusConnected) {
    publishRoomBroadcast({ action: 'LESSON_ENDED' });
  }
  publishGlobalActiveSessionState(false, endedCode);

  setTimeout(() => {
    disconnectFromLiveRoom(false);
    const normEnded = normalizeRoomCode(endedCode);
    try {
      sessionStorage.clear();
      if (normEnded) sessionStorage.removeItem('afet_session_started_at_' + normEnded);
      // Diğer bağımsız aktif yayınları localStorage('afet_active_sessions_map') içinde koru!
    } catch (e) {}
    activeClassCode = "";
    isClassCodeCreated = false;
    isInstructorSessionAuthenticated = false;
    isInstructor = false;
    userQuizScore = 0;
    userAnswers = {};
    const cleanUrl = window.location.origin + window.location.pathname;
    window.location.href = cleanUrl;
  }, 350);
}

function updateMicUI(active) {
  const micBtn = document.getElementById('micBtn');
  const micIcon = document.getElementById('micIcon');
  const micIconBox = document.getElementById('micIconBox');
  const micText = document.getElementById('micStatusText');

  if (active) {
    micBtn.classList.remove('bg-slate-800', 'border-slate-600');
    micBtn.classList.add('bg-emerald-600', 'border-emerald-400');
    micIconBox.className = "w-7 h-7 sm:w-10 sm:h-10 rounded-full bg-emerald-700 flex items-center justify-center text-white text-xs sm:text-lg shrink-0";
    micIcon.className = "fa-solid fa-microphone text-white";
    micText.innerText = "AÇIK";
    showToast("Mikrofonunuz AÇILDI.");
  } else {
    micBtn.classList.remove('bg-emerald-600', 'border-emerald-400');
    micBtn.classList.add('bg-slate-800', 'border-slate-600');
    micIconBox.className = "w-7 h-7 sm:w-10 sm:h-10 rounded-full bg-slate-700 flex items-center justify-center text-rose-400 text-xs sm:text-lg shrink-0";
    micIcon.className = "fa-solid fa-microphone-slash text-rose-400";
    micText.innerText = "KAPALI";
    setSpeakingState("Dinleniyor...", false);
    showToast("Mikrofonunuz KAPATILDI.");
  }
}

function updateCamUI(active) {
  const camBtn = document.getElementById('camBtn');
  const camIcon = document.getElementById('camIcon');
  const camIconBox = document.getElementById('camIconBox');
  const camText = document.getElementById('camStatusText');

  if (active) {
    camBtn.classList.remove('bg-slate-800', 'border-slate-600');
    camBtn.classList.add('bg-emerald-600', 'border-emerald-400');
    camIconBox.className = "w-7 h-7 sm:w-10 sm:h-10 rounded-full bg-emerald-700 flex items-center justify-center text-white text-xs sm:text-lg shrink-0";
    camIcon.className = "fa-solid fa-video text-white";
    camText.innerText = "AÇIK";
    showToast("Kameranız AÇILDI.");
  } else {
    camBtn.classList.remove('bg-emerald-600', 'border-emerald-400');
    camBtn.classList.add('bg-slate-800', 'border-slate-600');
    camIconBox.className = "w-7 h-7 sm:w-10 sm:h-10 rounded-full bg-slate-700 flex items-center justify-center text-rose-400 text-xs sm:text-lg shrink-0";
    camIcon.className = "fa-solid fa-video-slash text-rose-400";
    camText.innerText = "KAPALI";
    showToast("Kameranız KAPATILDI.");
  }
}

// 5. SÖZ İSTE / EL KALDIR (GERÇEK ZAMANLI SENKRONİZE)
function toggleHandRaise() {
  isHandRaised = !isHandRaised;
  updateHandUI(isHandRaised);

  if (isHandRaised) {
    showToast("Eğitmene söz istediğiniz canlı olarak iletildi ✋");
    addHandToList(currentUserName, myPeerId);
  } else {
    removeHandFromList(currentUserName, myPeerId);
  }
  publishRoomBroadcast({ action: 'HAND_UPDATE', handRaised: isHandRaised, peer: getMyPeerProfile() });
  renderClassroomPresenceUI();
}

function lowerHand() {
  isHandRaised = false;
  updateHandUI(false);
  removeHandFromList(currentUserName, myPeerId);
  publishRoomBroadcast({ action: 'HAND_UPDATE', handRaised: false, peer: getMyPeerProfile() });
  renderClassroomPresenceUI();
}

function updateHandUI(raised) {
  const handBtn = document.getElementById('handBtn');
  const handText = document.getElementById('handStatusText');
  const alertBar = document.getElementById('handRaisedAlert');

  if (raised) {
    handBtn.classList.add('custom-pulse', 'bg-amber-400');
    handText.innerText = "Sıradayım";
    alertBar.classList.remove('hidden');
  } else {
    handBtn.classList.remove('custom-pulse', 'bg-amber-400');
    handText.innerText = "Söz İste";
    alertBar.classList.add('hidden');
  }
}

// 6. GÖRÜNÜM DEĞİŞTİR & SUNUM / TEST TEK SAHİPLİK KİLİDİ
function updateQuizOwnerControlsUI() {
  const isOwner = isCurrentQuizOwner();
  const iQuizActions = document.getElementById('instructorQuizActions');
  if (iQuizActions) {
    iQuizActions.classList.toggle('hidden', !isOwner);
  }
  const restartBtn = document.getElementById('restartQuizBtn');
  if (restartBtn) {
    restartBtn.classList.toggle('hidden', !isOwner);
  }
}

function updateDocToolbarPermissions() {
  const hasDoc = Boolean(activeSyncedDocState);
  const isOwner = isCurrentDocOwner();
  const otherPresenting = isAnotherPeerPresenting();
  const canUpload = Boolean(isInstructor && !otherPresenting);
  const canEditOrNav = Boolean(hasDoc && isOwner);
  const canCloseArea = Boolean(isOwner || (isInstructor && !hasDoc));

  const uploadBtn = document.getElementById('docUploadLabelBtn');
  const heroUploadBtn = document.getElementById('heroUploadLabelBtn');
  const removeBtn = document.getElementById('docRemoveFileBtn');
  const closeBtn = document.getElementById('docCloseAreaBtn');
  const drawBtn = document.getElementById('toolDrawBtn');
  const highBtn = document.getElementById('toolHighlightBtn');
  const colorInp = document.getElementById('drawColor');
  const clearBtn = document.getElementById('docClearDrawBtn');
  const prevBtn = document.getElementById('pptxPrevBtn');
  const nextBtn = document.getElementById('pptxNextBtn');
  const tbPrev = document.getElementById('docToolbarPrevBtn');
  const tbNext = document.getElementById('docToolbarNextBtn');
  const floatNav = document.getElementById('docFloatingPageNav');

  if (uploadBtn) uploadBtn.classList.toggle('hidden', !canUpload);
  if (heroUploadBtn) heroUploadBtn.classList.toggle('hidden', !canUpload);
  if (removeBtn) removeBtn.classList.toggle('hidden', !canEditOrNav);
  if (closeBtn) closeBtn.classList.toggle('hidden', !canCloseArea);
  if (drawBtn) drawBtn.classList.toggle('hidden', !canEditOrNav);
  if (highBtn) highBtn.classList.toggle('hidden', !canEditOrNav);
  if (colorInp) colorInp.classList.toggle('hidden', !canEditOrNav);
  if (clearBtn) clearBtn.classList.toggle('hidden', !canEditOrNav);

  const isPptxOwner = Boolean(canEditOrNav && activeSyncedDocState && activeSyncedDocState.docType === 'pptx');
  if (prevBtn) prevBtn.classList.toggle('hidden', !isPptxOwner);
  if (nextBtn) nextBtn.classList.toggle('hidden', !isPptxOwner);
  if (tbPrev) {
    tbPrev.classList.toggle('hidden', !isPptxOwner);
    tbPrev.classList.toggle('flex', isPptxOwner);
  }
  if (tbNext) {
    tbNext.classList.toggle('hidden', !isPptxOwner);
    tbNext.classList.toggle('flex', isPptxOwner);
  }
  if (floatNav) floatNav.classList.toggle('hidden', !isPptxOwner);

  const lockBadge = document.getElementById('docOwnerLockBadge');
  const floatingOwnerPill = document.getElementById('docFloatingOwnerPill');
  const floatingOwnerText = document.getElementById('docFloatingOwnerText');
  const presName = (activeSyncedDocState && activeSyncedDocState.presenterName) || 'Eğitmen';

  if (lockBadge) {
    if (!hasDoc) {
      lockBadge.classList.add('hidden');
    } else {
      lockBadge.classList.remove('hidden');
      if (isOwner) {
        lockBadge.textContent = 'Sunum Sahibi (Siz)';
        lockBadge.className = 'bg-emerald-500/20 text-emerald-200 border border-emerald-400/50 text-[10px] font-black px-1.5 py-0.5 rounded-md';
      } else {
        lockBadge.textContent = 'Salt Görünüm';
        lockBadge.className = 'bg-amber-500/20 text-amber-200 border border-amber-400/40 text-[10px] font-black px-1.5 py-0.5 rounded-md';
      }
    }
  }

  if (floatingOwnerPill && floatingOwnerText) {
    if (!hasDoc) {
      floatingOwnerPill.classList.add('hidden');
    } else {
      floatingOwnerPill.classList.remove('hidden');
      floatingOwnerText.textContent = isOwner
        ? `Sunum: ${presName} (Siz)`
        : `Sunum: ${presName} • Salt Görünüm`;
    }
  }

  if (!canEditOrNav && docTool !== 'pan') {
    setDocTool('pan');
  }
}

function fitQuizToViewport() {
  const qv = document.getElementById('quizView');
  if (!qv || qv.classList.contains('hidden')) return;
  const card = document.getElementById('quizCard');
  const grid = document.getElementById('quizOptionsGrid');
  const premise = document.getElementById('quizPremise');
  const stem = document.getElementById('quizStem');
  const expBox = document.getElementById('quizExplanationBox');
  if (!card || !grid || card.classList.contains('hidden')) return;

  // Sıfırla ve sığıp sığmadığını ölç
  if (premise) premise.style.fontSize = '';
  if (stem) stem.style.fontSize = '';
  if (expBox) expBox.style.fontSize = '';
  grid.querySelectorAll('button').forEach(b => { b.style.fontSize = ''; });

  const availH = qv.clientHeight;
  if (availH <= 0) return;
  const headerBar = document.getElementById('quizHeaderBar');
  const headerH = headerBar ? headerBar.offsetHeight : 42;
  const cardH = card.offsetHeight;
  const optCount = grid.children.length || 4;
  const isTwoCol = window.innerWidth >= 640;
  const rows = isTwoCol ? Math.ceil(optCount / 2) : optCount;
  const minGridNeeded = rows * (isTwoCol ? 48 : 38) + 16;

  if (headerH + cardH + minGridNeeded > availH) {
    if (premise) premise.style.fontSize = '11px';
    if (stem) stem.style.fontSize = window.innerWidth >= 640 ? '15px' : '12.5px';
    if (expBox) expBox.style.fontSize = '10.5px';
    grid.querySelectorAll('button .flex-1').forEach(d => {
      d.style.fontSize = window.innerWidth >= 640 ? '13px' : '11.5px';
    });
  }
}

function syncPresentationFocusMode() {
  const docFocusActive = Boolean(currentMainView === 'doc' && hasActiveLoadedPresentation());
  const quizFocusActive = Boolean(currentMainView === 'quiz');
  const wasDocActive = document.body.classList.contains('presentation-focus-mode');
  const wasQuizActive = document.body.classList.contains('quiz-focus-mode');

  document.body.classList.toggle('presentation-focus-mode', docFocusActive);
  document.body.classList.toggle('quiz-focus-mode', quizFocusActive);

  if (typeof renderClassroomPresenceUI === 'function') {
    renderClassroomPresenceUI();
  }
  if (docFocusActive !== wasDocActive || docFocusActive) {
    requestAnimationFrame(() => {
      fitDocToViewport();
      setTimeout(() => {
        fitDocToViewport();
        resizeAnnotationCanvas();
      }, 80);
    });
  }
  if (quizFocusActive !== wasQuizActive || quizFocusActive) {
    requestAnimationFrame(() => {
      fitQuizToViewport();
      setTimeout(fitQuizToViewport, 80);
    });
  }
}

function hasActiveLoadedPresentation() {
  const tl = document.getElementById('docTransformLayer');
  return Boolean(activeSyncedDocState || (tl && !tl.classList.contains('hidden')));
}

function syncDocActionButtonsState(hasDoc) {
  const isOwner = isCurrentDocOwner();
  const removeBtn = document.getElementById('docRemoveFileBtn');
  const uploadText = document.getElementById('docUploadBtnText');
  const uploadShort = document.getElementById('docUploadBtnShortText');
  if (removeBtn) {
    removeBtn.classList.toggle('hidden', !isOwner || !hasDoc);
  }
  if (uploadText) {
    uploadText.textContent = (hasDoc && isOwner) ? 'Yenisini Yükle' : 'Dosya / Sunum Yükle';
  }
  if (uploadShort) {
    uploadShort.textContent = (hasDoc && isOwner) ? 'Yeni' : 'Yükle';
  }
  if (!hasDoc || !isOwner) {
    const floatNav = document.getElementById('docFloatingPageNav');
    const tbPrev = document.getElementById('docToolbarPrevBtn');
    const tbNext = document.getElementById('docToolbarNextBtn');
    if (floatNav) floatNav.classList.add('hidden');
    if (tbPrev) { tbPrev.classList.add('hidden'); tbPrev.classList.remove('flex'); }
    if (tbNext) { tbNext.classList.add('hidden'); tbNext.classList.remove('flex'); }
  }
  updateDocToolbarPermissions();
}

function switchMainView(mode, skipBroadcast = false) {
  // Başka biri aktif sunum veya test yürütüyorsa diğer kullanıcılar sınıfın sahnesini değiştiremez
  if (!skipBroadcast) {
    if (isAnotherPeerPresenting() && mode !== 'doc') {
      showToast(`Şu anda ${activeSyncedDocState.presenterName || 'sunum sahibi'} sunum yapıyor. Sunumu yalnızca açan kişi kapatabilir.`);
      return;
    }
    if (isAnotherPeerRunningQuiz() && mode !== 'quiz') {
      showToast(`Şu anda ${activeQuizMeta.hostName || 'eğitmen'} canlı test yürütüyor.`);
      return;
    }
  }

  if (mode !== 'doc') {
    pauseDocMediaPlayback();
  }
  currentMainView = mode;
  const videoView = document.getElementById('videoView');
  const docView = document.getElementById('docView');
  const quizView = document.getElementById('quizView');

  const btnVideo = document.getElementById('viewVideoBtn');
  const btnDoc = document.getElementById('viewDocBtn');
  const btnQuiz = document.getElementById('viewQuizBtn');
  const mobVideo = document.getElementById('mobViewVideoBtn');
  const mobDoc = document.getElementById('mobViewDocBtn');
  const mobQuiz = document.getElementById('mobViewQuizBtn');

  if (videoView) videoView.classList.add('hidden');
  if (docView) docView.classList.add('hidden');
  if (quizView) quizView.classList.add('hidden');

  const inactiveDesktop = "flex items-center gap-1.5 px-2.5 py-1.5 rounded-lg text-xs font-bold transition text-slate-300 hover:text-white";
  const inactiveMobile = "py-1.5 px-2 rounded-xl text-xs font-bold transition bg-slate-800 text-slate-300 border border-slate-700 flex items-center justify-center gap-1.5";
  if (btnVideo) btnVideo.className = inactiveDesktop;
  if (btnDoc) btnDoc.className = inactiveDesktop;
  if (btnQuiz) btnQuiz.className = inactiveDesktop;
  if (mobVideo) mobVideo.className = inactiveMobile;
  if (mobDoc) mobDoc.className = inactiveMobile;
  if (mobQuiz) mobQuiz.className = inactiveMobile;

  if (mode === 'video') {
    enableQuizFooterMode(false);
    if (videoView) videoView.classList.remove('hidden');
    if (btnVideo) btnVideo.className = "flex items-center gap-1.5 px-2.5 py-1.5 rounded-lg text-xs font-bold transition bg-indigo-600 text-white shadow";
    if (mobVideo) mobVideo.className = "py-1.5 px-2 rounded-xl text-xs font-bold transition bg-indigo-600 text-white shadow flex items-center justify-center gap-1.5";
  } else if (mode === 'doc') {
    enableQuizFooterMode(false);
    if (docView) docView.classList.remove('hidden');
    if (btnDoc) btnDoc.className = "flex items-center gap-1.5 px-2.5 py-1.5 rounded-lg text-xs font-bold transition bg-indigo-600 text-white shadow";
    if (mobDoc) mobDoc.className = "py-1.5 px-2 rounded-xl text-xs font-bold transition bg-indigo-600 text-white shadow flex items-center justify-center gap-1.5";
    updateDocToolbarPermissions();
    requestAnimationFrame(() => {
      fitDocToViewport();
      setTimeout(() => {
        fitDocToViewport();
        resizeAnnotationCanvas();
      }, 90);
    });
  } else if (mode === 'quiz') {
    enableQuizFooterMode(false);
    closeInstructorPanel();
    updateQuizOwnerControlsUI();
    if (quizView) quizView.classList.remove('hidden');
    if (btnQuiz) btnQuiz.className = "flex items-center gap-1.5 px-2.5 py-1.5 rounded-lg text-xs font-bold transition bg-purple-600 text-white shadow";
    if (mobQuiz) mobQuiz.className = "py-1.5 px-2 rounded-xl text-xs font-bold transition bg-purple-600 text-white shadow flex items-center justify-center gap-1.5";
    if (activeQuizLiveStatus === 'finished') {
      showQuizResults(true);
    } else {
      renderQuizQuestion(currentQuizIndex);
    }
  }

  syncPresentationFocusMode();
  const canBroadcastSwitch = !skipBroadcast && isInstructor && !isAnotherPeerPresenting() && !isAnotherPeerRunningQuiz() &&
    ((mode === 'doc' && isCurrentDocOwner()) || (mode === 'quiz' && isCurrentQuizOwner()) || (mode === 'video' && (!activeSyncedDocState || isCurrentDocOwner())));
  if (canBroadcastSwitch) {
    publishRoomBroadcast({ action: 'VIEW_SWITCH', view: mode, senderPeerId: myPeerId }, 1);
  }
}

let modalRequireName = false;
let modalRequirePassword = true;

// 7. GÜVENLİK MODALI VE OTURUM KONTROLÜ (ŞİFRE 1 KEZ İSTENİR: @Fruwruci9)
function openPasswordModal(title, desc, callback, options = {}) {
  if (getPortalRole() !== 'instructor') return;
  const pModal = document.getElementById('passwordModal');
  if (!pModal) return;
  const tEl = document.getElementById('modalTitle');
  const dEl = document.getElementById('modalDesc');
  const nameWrap = document.getElementById('modalNameInputWrap');
  const nameInp = document.getElementById('modalNameInput');
  const inp = document.getElementById('modalPasswordInput');

  modalRequireName = Boolean(options && options.requireName);
  modalRequirePassword = !(options && options.requirePassword === false);

  if (tEl) tEl.innerText = title;
  if (dEl) dEl.innerText = desc;
  if (nameWrap) nameWrap.classList.toggle('hidden', !modalRequireName);
  if (nameInp) {
    nameInp.value = (options && typeof options.initialName === 'string') ? options.initialName : '';
  }
  if (inp) {
    inp.value = "";
    inp.classList.toggle('hidden', !modalRequirePassword);
  }
  modalActionCallback = callback;
  pModal.classList.remove('hidden');
  if (modalRequireName && nameInp && !nameInp.value.trim()) {
    nameInp.focus();
  } else if (modalRequirePassword && inp) {
    inp.focus();
  } else if (nameInp && modalRequireName) {
    nameInp.focus();
  }
}

function closePasswordModal() {
  const pModal = document.getElementById('passwordModal');
  if (pModal) pModal.classList.add('hidden');
  modalActionCallback = null;
  modalRequireName = false;
  modalRequirePassword = true;
}

function confirmPasswordModal() {
  if (getPortalRole() !== 'instructor') return;
  const nameInp = document.getElementById('modalNameInput');
  const inp = document.getElementById('modalPasswordInput');

  if (modalRequireName) {
    const typedName = nameInp ? nameInp.value.trim() : "";
    if (!typedName) {
      showToast("Lütfen Ad Soyad bilginizi giriniz!");
      if (nameInp) nameInp.focus();
      return;
    }
    const mainNameInp = document.getElementById('instructorFullNameInput');
    if (mainNameInp) mainNameInp.value = typedName;
  }

  if (modalRequirePassword) {
    if (!inp) return;
    const pass = inp.value.trim();
    if (pass !== MASTER_KEY) {
      showToast("Hatalı güvenlik şifresi!");
      inp.value = "";
      inp.focus();
      return;
    }
    isInstructorSessionAuthenticated = true;
    sessionStorage.setItem('afet_instructor_authed', 'true');
  }

  const cb = modalActionCallback;
  closePasswordModal();
  if (modalRequirePassword || isInstructorSessionAuthenticated) {
    showToast(modalRequirePassword ? "Şifre doğrulandı! Eğitmen yetkisi aktif edildi." : "Bilgiler doğrulandı! Yayına bağlanılıyor...");
  }
  if (cb) cb();
}

function closeInstructorPanel() {
  const panel = document.getElementById('instructorPanel');
  if (panel) panel.classList.add('hidden');
}

function toggleInstructorPanel() {
  const panel = document.getElementById('instructorPanel');
  if (!panel) return;
  panel.classList.toggle('hidden');
}

function requestInstructorAccess() {
  if (getPortalRole() !== 'instructor') return;
  if (isInstructor) {
    toggleInstructorPanel();
  } else if (isInstructorSessionAuthenticated) {
    enterInstructorMode(true, true);
  } else {
    openPasswordModal("Eğitmen / Moderatör Masası Girişi", "Yönetici paneline erişmek için şifrenizi giriniz:", () => {
      enterInstructorMode(true, true);
    });
  }
}

function enterInstructorMode(fromPasswordVerification = false, openPanelExplicitly = null) {
  if (getPortalRole() !== 'instructor') return;
  isInstructor = true;
  const roleLabel = document.getElementById('roleLabel');
  if (roleLabel) roleLabel.innerText = "Eğitmen Masası";
  const btn = document.getElementById('roleToggleBtn');
  if (btn) btn.classList.replace('bg-indigo-700', 'bg-amber-600');
  const panel = document.getElementById('instructorPanel');
  const shouldOpenPanel = (openPanelExplicitly === true) || (openPanelExplicitly !== false && window.innerWidth >= 768);
  if (panel) {
    panel.classList.toggle('hidden', !shouldOpenPanel);
  }

  const vSwitch = document.getElementById('viewSwitcherContainer');
  if (vSwitch) {
    vSwitch.classList.add('hidden', 'md:flex');
  }
  const mobBar = document.getElementById('mobileInstructorViewBar');
  if (mobBar) mobBar.classList.remove('hidden');

  const deskDisplay = document.getElementById('deskClassCodeDisplay');
  if (deskDisplay && activeClassCode) {
    deskDisplay.innerText = activeClassCode;
  }
  const hEndBtn = document.getElementById('headerEndLessonBtn');
  if (hEndBtn) {
    hEndBtn.classList.remove('hidden');
    hEndBtn.classList.add('hidden', 'md:flex');
  }

  if (!activeSyncedDocState && activeQuizLiveStatus === 'idle' && currentMainView !== 'video') {
    switchMainView('video', true);
  }
  updateQuizOwnerControlsUI();
  updateDocToolbarPermissions();
  publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() }, 1);
  renderClassroomPresenceUI();
  showToast(fromPasswordVerification
    ? "Şifre doğrulandı! Eğitmen yetkisi aktif edildi."
    : (shouldOpenPanel
      ? "Eğitmen / Moderatör Masası açıldı. Tüm yetkiler aktif."
      : "Eğitmen yetkisi aktif. Kameralar gösteriliyor."));
}

function exitInstructorMode() {
  isInstructor = false;
  const roleLabel = document.getElementById('roleLabel');
  if (roleLabel) roleLabel.innerText = "Eğitmen / Moderatör Masası";
  const btn = document.getElementById('roleToggleBtn');
  if (btn) btn.classList.replace('bg-amber-600', 'bg-indigo-700');
  const panel = document.getElementById('instructorPanel');
  if (panel) panel.classList.add('hidden');

  const vSwitch = document.getElementById('viewSwitcherContainer');
  if (vSwitch) {
    vSwitch.classList.add('hidden');
    vSwitch.classList.remove('md:flex');
  }
  const mobBar = document.getElementById('mobileInstructorViewBar');
  if (mobBar) mobBar.classList.add('hidden');

  const iQuizActions = document.getElementById('instructorQuizActions');
  if (iQuizActions) iQuizActions.classList.add('hidden');
  const hEndBtn = document.getElementById('headerEndLessonBtn');
  if (hEndBtn) {
    hEndBtn.classList.add('hidden');
    hEndBtn.classList.remove('md:flex');
  }
  const restartBtn = document.getElementById('restartQuizBtn');
  if (restartBtn) restartBtn.classList.add('hidden');

  updateDocToolbarPermissions();
  switchMainView('video', true);
  publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() });
  renderClassroomPresenceUI();
  showToast("Katılımcı moduna geçildi.");
}

// 8. TOPLANTIDAN SEÇİLEN KİŞİYİ ATMA (GERÇEK KOMUT GÖNDERİR)
function kickParticipant(id, name) {
  if (confirm(`${name} kullanıcısını toplantıdan çıkarmak istediğinize emin misiniz?`)) {
    publishDirectToPeer(id, { action: 'MOD_COMMAND', command: 'KICK' });
    roomPeers.delete(id);
    closePeerConnection(id);
    removeHandFromList(name, id);
    renderClassroomPresenceUI();
    showToast(`${name} toplantıdan çıkarıldı.`);
  }
}

// 9. EKRAN KAYDI VE EKRAN GÖRÜNTÜSÜ ENGELLEME GÜVENLİK MOTORU (MASAÜSTÜ & MOBİL)
function handleRecordClick() {
  showToast("Bu eğitim platformunda ekran ve ders kaydı alınması yasaktır.");
}

function startLessonRecording() {
  showToast("Bu eğitim platformunda ekran ve ders kaydı alınması yasaktır.");
}

function stopLessonRecording() {}

function triggerAntiCaptureShield(reasonType = 'shortcut', holdMs = 3200) {
  const shield = document.getElementById('antiCaptureShield');
  const reasonEl = document.getElementById('antiCaptureShieldReason');
  const resumeBtn = document.getElementById('antiCaptureResumeBtn');
  if (!shield) return;

  if (reasonType === 'background') {
    if (reasonEl) {
      reasonEl.textContent = "Güvenlik politikası gereği arka planda ekran görüntüsü ve ekran kaydı koruması etkinleştirildi. Canlı sınıf ses bağlantınız kesintisiz devam etmektedir.";
    }
    if (resumeBtn) resumeBtn.classList.add('hidden');
    shield.classList.remove('hidden');
    return;
  }

  antiCaptureLockUntil = Date.now() + holdMs;
  if (reasonEl) {
    reasonEl.textContent = "Bu eğitimde telefon ve bilgisayarda ekran kaydı veya ekran görüntüsü alınması yasaktır! Canlı ses bağlantınız kesintisiz devam etmektedir.";
  }
  if (resumeBtn) resumeBtn.classList.remove('hidden');
  shield.classList.remove('hidden');

  if (navigator.clipboard && typeof navigator.clipboard.writeText === 'function') {
    navigator.clipboard.writeText('Bu eğitimde ekran görüntüsü ve ekran kaydı alınması yasaktır.').catch(() => {});
  }

  showToast("Ekran kaydı ve ekran görüntüsü alınması yasaktır!");

  if (antiCaptureAutoTimer) clearTimeout(antiCaptureAutoTimer);
  antiCaptureAutoTimer = setTimeout(() => {
    if (document.visibilityState === 'visible' && Date.now() >= antiCaptureLockUntil) {
      dismissAntiCaptureShield();
    }
  }, holdMs + 150);
}

function dismissAntiCaptureShield() {
  antiCaptureLockUntil = 0;
  if (antiCaptureAutoTimer) {
    clearTimeout(antiCaptureAutoTimer);
    antiCaptureAutoTimer = null;
  }
  if (document.visibilityState === 'hidden') return;
  const shield = document.getElementById('antiCaptureShield');
  if (shield) shield.classList.add('hidden');
}

function hardenMediaElementAgainstCapture(el) {
  if (!el || el.nodeType !== 1) return;
  const tag = el.tagName;
  if (tag === 'VIDEO') {
    el.disablePictureInPicture = true;
    el.disableRemotePlayback = true;
    el.setAttribute('disablePictureInPicture', '');
    el.setAttribute('disableRemotePlayback', '');
    el.setAttribute('controlsList', 'nodownload nofullscreen noremoteplayback');
    el.setAttribute('draggable', 'false');
  } else if (tag === 'IMG' || tag === 'CANVAS') {
    el.setAttribute('draggable', 'false');
  }
}

function initAntiScreenRecordingProtection() {
  // 1. Tarayıcı Kayıt API'lerini (MediaRecorder, captureStream, Picture-in-Picture) Tamamen Devre Dışı Bırak
  const blockedCaptureFn = function () {
    triggerAntiCaptureShield('api', 3500);
    throw new DOMException('Bu platformda ekran ve ders kaydı alınması yasaktır.', 'NotAllowedError');
  };

  try {
    const BlockedMediaRecorder = function () {
      blockedCaptureFn();
    };
    BlockedMediaRecorder.isTypeSupported = () => false;
    Object.defineProperty(window, 'MediaRecorder', {
      value: BlockedMediaRecorder,
      writable: false,
      configurable: false
    });
  } catch (e) {
    try { window.MediaRecorder = undefined; } catch (err) {}
  }

  try {
    if (typeof HTMLCanvasElement !== 'undefined') {
      HTMLCanvasElement.prototype.captureStream = blockedCaptureFn;
      if ('mozCaptureStream' in HTMLCanvasElement.prototype) {
        HTMLCanvasElement.prototype.mozCaptureStream = blockedCaptureFn;
      }
    }
  } catch (e) {}

  try {
    if (typeof HTMLMediaElement !== 'undefined') {
      HTMLMediaElement.prototype.captureStream = blockedCaptureFn;
      if ('mozCaptureStream' in HTMLMediaElement.prototype) {
        HTMLMediaElement.prototype.mozCaptureStream = blockedCaptureFn;
      }
    }
  } catch (e) {}

  try {
    if (typeof HTMLVideoElement !== 'undefined' && HTMLVideoElement.prototype.requestPictureInPicture) {
      HTMLVideoElement.prototype.requestPictureInPicture = () => Promise.reject(
        new DOMException('Görüntü aktarımı ve kayıt koruması aktif.', 'NotAllowedError')
      );
    }
  } catch (e) {}

  // getDisplayMedia kilidi: Katılımcı portalında tamamen kapalı; eğitmen portalında yalnızca yetkili sunum paylaşım tuşuyla ve bu sekmeyi hariç tutarak çalışır
  try {
    if (navigator.mediaDevices && typeof navigator.mediaDevices.getDisplayMedia === 'function') {
      navigator.mediaDevices.getDisplayMedia = function (constraints) {
        if (getPortalRole() === 'instructor' && isInstructor && _authorizedInstructorDisplayShareToken && _nativeGetDisplayMedia) {
          _authorizedInstructorDisplayShareToken = false;
          const safeConstraints = {
            ...(constraints || { video: true, audio: true }),
            selfBrowserSurface: 'exclude',
            preferCurrentTab: false
          };
          return _nativeGetDisplayMedia(safeConstraints);
        }
        _authorizedInstructorDisplayShareToken = false;
        triggerAntiCaptureShield('api', 3500);
        return Promise.reject(new DOMException('Bu platformda ekran kaydı alınması yasaktır.', 'NotAllowedError'));
      };
    }
  } catch (e) {}

  // 2. Mevcut ve Dinamik Eklenen Tüm Video / Görsel / Tuval Elemanlarını Koru
  document.querySelectorAll('video, img, canvas').forEach(hardenMediaElementAgainstCapture);
  if (typeof MutationObserver !== 'undefined' && document.body) {
    const mediaMo = new MutationObserver((mutations) => {
      mutations.forEach((m) => {
        m.addedNodes.forEach((node) => {
          if (node && node.nodeType === 1) {
            hardenMediaElementAgainstCapture(node);
            if (node.querySelectorAll) {
              node.querySelectorAll('video, img, canvas').forEach(hardenMediaElementAgainstCapture);
            }
          }
        });
      });
    });
    mediaMo.observe(document.body, { childList: true, subtree: true });
  }

  // 3. Sağ Tık, Uzun Basma Kaydetme ve Sürüklemeyi Engelle (Metin giriş kutuları hariç)
  const isEditableInput = (target) => Boolean(target && target.closest && target.closest('input, textarea, [contenteditable="true"]'));

  document.addEventListener('contextmenu', (e) => {
    if (!isEditableInput(e.target)) {
      e.preventDefault();
    }
  }, true);

  document.addEventListener('dragstart', (e) => {
    if (!isEditableInput(e.target)) {
      e.preventDefault();
    }
  }, true);

  document.addEventListener('copy', (e) => {
    if (!isEditableInput(e.target)) {
      e.preventDefault();
    }
  }, true);

  // 4. Bilgisayar & Mobil Klavye Ekran Kaydı / Ekran Görüntüsü / Yazdırma Kısayollarını Yakala
  const handleCaptureKeyAttempt = (e) => {
    const key = String(e.key || '');
    const lower = key.toLowerCase();
    const isPrintScreen = key === 'PrintScreen' || e.code === 'PrintScreen' || e.keyCode === 44;
    const isMacShotOrRecord = e.metaKey && e.shiftKey && ['3', '4', '5', '6', 's', 'r'].includes(lower);
    const isWinGameBarOrSnip = (e.metaKey && e.altKey && lower === 'r') || (e.metaKey && e.shiftKey && lower === 's');
    const isCtrlPrintOrSave = (e.ctrlKey || e.metaKey) && (lower === 'p' || lower === 's');
    const isBrowserShot = e.ctrlKey && e.shiftKey && lower === 's';

    if (isPrintScreen || isMacShotOrRecord || isWinGameBarOrSnip || isCtrlPrintOrSave || isBrowserShot) {
      e.preventDefault();
      e.stopPropagation();
      triggerAntiCaptureShield('shortcut', 3200);
      return false;
    }
  };

  window.addEventListener('keydown', handleCaptureKeyAttempt, true);
  window.addEventListener('keyup', (e) => {
    if (e.key === 'PrintScreen' || e.code === 'PrintScreen' || e.keyCode === 44) {
      e.preventDefault();
      e.stopPropagation();
      triggerAntiCaptureShield('shortcut', 3200);
    }
  }, true);

  window.addEventListener('beforeprint', (e) => {
    e.preventDefault();
    triggerAntiCaptureShield('print', 3500);
  });

  // 5. Picture-in-Picture açılmasını anında kapat
  document.addEventListener('enterpictureinpicture', () => {
    if (document.exitPictureInPicture) {
      document.exitPictureInPicture().catch(() => {});
    }
    triggerAntiCaptureShield('pip', 2500);
  }, true);
}

initAntiScreenRecordingProtection();

// 10. KVKK BİLGİLENDİRME ŞERİDİ (TÜM SINIFLA SENKRONİZE 1 KEZ AKIP OTOMATİK KAPANMA)
let kvkkAutoTimer = null;

function toggleKvkkBanner(skipBroadcast = false, forceState = null) {
  const shouldOpen = forceState !== null ? Boolean(forceState) : !isKvkkActive;
  if (shouldOpen) {
    openKvkkBannerUI();
    if (!skipBroadcast && isInstructor) {
      publishRoomBroadcast({ action: 'KVKK_SYNC', active: true });
    }
  } else {
    closeKvkkBannerManually(true);
    if (!skipBroadcast && isInstructor) {
      publishRoomBroadcast({ action: 'KVKK_SYNC', active: false });
    }
  }
}

function openKvkkBannerUI() {
  const banner = document.getElementById('kvkkBanner');
  const textEl = document.getElementById('kvkkMarqueeText');
  const btn = document.getElementById('kvkkToggleBtn');
  const label = document.getElementById('kvkkBtnLabel');

  isKvkkActive = true;
  if (banner) banner.classList.remove('hidden');
  if (label) label.innerText = "KVKK Uyarısı Kapat";
  if (btn) btn.classList.replace('bg-slate-800', 'bg-amber-600');

  if (textEl) {
    textEl.classList.remove('animate-marquee-once');
    void textEl.offsetWidth;
    textEl.classList.add('animate-marquee-once');
    textEl.onanimationend = () => {
      closeKvkkBannerAutomatically();
    };
  }

  showToast("KVKK kayan uyarı şeridi aktif.");
  clearTimeout(kvkkAutoTimer);
  kvkkAutoTimer = setTimeout(() => {
    if (isKvkkActive) closeKvkkBannerAutomatically();
  }, 51000);
}

function closeKvkkBannerAutomatically() {
  const banner = document.getElementById('kvkkBanner');
  const textEl = document.getElementById('kvkkMarqueeText');
  const btn = document.getElementById('kvkkToggleBtn');
  const label = document.getElementById('kvkkBtnLabel');

  if (banner) banner.classList.add('hidden');
  if (textEl) {
    textEl.classList.remove('animate-marquee-once');
    textEl.onanimationend = null;
  }
  clearTimeout(kvkkAutoTimer);
  isKvkkActive = false;
  if (label) label.innerText = "KVKK Uyarısı Aç";
  if (btn) btn.classList.replace('bg-amber-600', 'bg-slate-800');
}

function closeKvkkBannerManually(silent = false) {
  closeKvkkBannerAutomatically();
  if (!silent) showToast("KVKK şeridi kapatıldı.");
}

// 10.1 AKTİF KAMERALAR & KONUŞMACI ŞERİDİ YÖNETİMİ
let onlySpeakerMode = false;

function toggleSpeakerOnlyFilter() {
  onlySpeakerMode = !onlySpeakerMode;
  const extraContainer = document.getElementById('extraCamerasContainer');
  const btn = document.getElementById('filterSpeakerOnlyBtn');
  const label = document.getElementById('filterSpeakerLabel');

  if (onlySpeakerMode) {
    if (extraContainer) extraContainer.classList.add('hidden');
    if (btn) btn.className = "min-h-[34px] flex items-center gap-1.5 bg-indigo-600 hover:bg-indigo-500 active:scale-95 text-white text-[11px] font-black px-2.5 py-1.5 rounded-xl border border-indigo-400 shadow transition";
    if (label) label.innerText = "Sadece Konuşan (Aktif)";
    showToast("Filtre: Sadece Eğitmen ve Konuşan gösteriliyor.");
  } else {
    if (extraContainer) extraContainer.classList.remove('hidden');
    if (btn) btn.className = "min-h-[34px] flex items-center gap-1.5 bg-slate-800 hover:bg-slate-700 active:scale-95 text-white text-[11px] font-bold px-2.5 py-1.5 rounded-xl border border-slate-700 transition";
    if (label) label.innerText = "Sadece Eğitmen / Konuşan";
    showToast("Filtre: Tüm katılımcılar gösteriliyor.");
  }
  renderClassroomPresenceUI();
}

function setSpeakingState(name, isSpeaking) {
  const nameEl = document.getElementById('activeSpeakerName');
  const badgeEl = document.getElementById('activeSpeakerBadge');
  const statusEl = document.getElementById('activeSpeakerStatus');
  const pulseDot = document.getElementById('speakerPulseDot');
  const card = document.getElementById('activeSpeakerCard');

  if (isSpeaking) {
    if (nameEl) nameEl.innerText = name;
    if (badgeEl) badgeEl.classList.remove('hidden');
    if (pulseDot) pulseDot.classList.remove('hidden');
    if (statusEl) statusEl.innerText = "Mikrofon aktif & konuşuyor";
    if (card) card.classList.add('border-emerald-400', 'shadow-emerald-950/60');
  } else {
    if (nameEl) nameEl.innerText = "Dinleniyor...";
    if (badgeEl) badgeEl.classList.add('hidden');
    if (pulseDot) pulseDot.classList.add('hidden');
    if (statusEl) statusEl.innerText = "Sınıf dinlemede";
    if (card) card.classList.remove('border-emerald-400', 'shadow-emerald-950/60');
  }
}

// 11. KVKK UYARISINI SOHBETE GÖNDER (TÜM SINIFIN SOHBETİNE İLETİLİR)
function publishKvkkToChat() {
  const senderLabel = currentUserName + " (Eğitmen)";
  publishRoomBroadcast({ action: 'CHAT_MSG', sender: senderLabel, text: kvkkOfficialText });
  appendChatMessage(senderLabel, kvkkOfficialText, true);
  showToast("KVKK yasal bildirim metni tüm sınıfın sohbetine iletildi.");
  const chatDrawer = document.getElementById('chatDrawer');
  if (chatDrawer && chatDrawer.classList.contains('hidden')) {
    toggleChatPanel();
  }
}

// 12. CANLI DEĞERLENDİRME TESTİ MOTORU
function parseQuestionsFromRawText(rawText) {
  const parsedList = [];
  const blocks = rawText.split(/(?=Soru\s*\d+\s*:)/gi).filter(b => b.trim().length > 0);

  for (const block of blocks) {
    const qMatch = block.match(/Soru\s*(\d+)\s*:\s*([\s\S]*?)(?=Soru Kökü:|$)/i);
    const stemMatch = block.match(/Soru Kökü:\s*([\s\S]*?)(?=[A-Ea-e]\s*[).:\-]|$)/i);
    const ansMatch = block.match(/Cevap:\s*([A-Ea-e])/i);
    const expMatch = block.match(/Açıklama:\s*([\s\S]*)$/i);

    const options = {};
    const optLetters = ['A', 'B', 'C', 'D', 'E'];

    // 1. Satır başı şık formatı (A) ..., B) ... vb.)
    for (const letter of optLetters) {
      const regex = new RegExp(`^[ \\t]*${letter}[).:\\-]\\s*([^\\r\\n]+)`, 'im');
      const m = block.match(regex);
      if (m && m[1]) {
        options[letter] = m[1].trim();
      }
    }

    // 2. Eğer satır başından yakalanamadıysa ardışık / satır içi şık formatı
    if (Object.keys(options).length < 2) {
      for (let i = 0; i < optLetters.length; i++) {
        const letter = optLetters[i];
        const nextLetters = optLetters.slice(i + 1).join('');
        const pattern = nextLetters ? `(?:[${nextLetters}][).:\\-]|Cevap:|$)` : `(?:Cevap:|$)`;
        const regex = new RegExp(`(?:^|[\\s])${letter}[).:\\-]\\s*([\\s\\S]*?)(?=${pattern})`, 'i');
        const m = block.match(regex);
        if (m && m[1]) {
          options[letter] = m[1].trim();
        }
      }
    }

    if (stemMatch && ansMatch) {
      const qNum = qMatch ? qMatch[1].trim() : (parsedList.length + 1);
      const premise = qMatch ? qMatch[2].trim() : "";
      const stem = stemMatch[1].trim();
      const answer = ansMatch[1].trim().toUpperCase();
      const explanation = expMatch ? expMatch[1].trim() : "";

      parsedList.push({
        num: qNum,
        premise,
        stem,
        options,
        answer,
        explanation
      });
    }
  }
  return parsedList;
}

function toggleQuizEditorModal() {
  const modal = document.getElementById('quizEditorModal');
  modal.classList.toggle('hidden');
  if (!modal.classList.contains('hidden') && !document.getElementById('quizRawTextInput').value) {
    document.getElementById('quizRawTextInput').value = defaultQuizRawTemplate;
  }
}

function loadSampleQuizQuestions() {
  document.getElementById('quizRawTextInput').value = defaultQuizRawTemplate;
  showToast("Örnek afet ve ilkyardım soruları yüklendi.");
}

function saveAndParseQuestions() {
  const raw = document.getElementById('quizRawTextInput').value;
  const list = parseQuestionsFromRawText(raw);
  if (list.length === 0) {
    showToast("Format okunamadı! Lütfen Soru Kökü ve Cevap satırlarını kontrol edin.");
    return;
  }

  // Soruları Hazırlayan Kişi / Kurum
  const authorInput = document.getElementById('quizAuthorInput');
  if (authorInput && authorInput.value.trim()) {
    quizAuthor = authorInput.value.trim();
  }

  // Soru Başına Süre Ayarı (20, 25, 30, 40, 50, 60, 75 saniye)
  const timerSelect = document.getElementById('quizTimerSelect');
  if (timerSelect && timerSelect.value) {
    quizDuration = parseInt(timerSelect.value) || 30;
  }

  quizQuestions = list;
  currentQuizIndex = 0;
  userQuizScore = 0;
  userAnswers = {};

  const countBadge = document.getElementById('quizBadgeCount');
  if (countBadge) countBadge.innerText = `${list.length} Soru Hazır`;

  toggleQuizEditorModal();
  showToast(`${list.length} adet soru ve ayarlar başarıyla kaydedildi!`);
}

// 12.1 TESTİ GÖNDER & SÜRE SEÇİMİ BAŞLATMA KONTROLLERİ
let selectedQuizLaunchDuration = 30;

function openQuizLaunchModal() {
  if (!isInstructor) return;
  if (isAnotherPeerRunningQuiz()) {
    showToast(`Şu anda ${activeQuizMeta.hostName || 'başka bir eğitmen'} canlı test yürütüyor. Aynı anda tek bir test başlatılabilir.`);
    return;
  }
  if (isAnotherPeerPresenting()) {
    showToast(`Şu anda ${activeSyncedDocState.presenterName || 'başka bir eğitmen'} sunum yapıyor. Sunum kapanmadan test başlatılamaz.`);
    return;
  }
  if (quizQuestions.length === 0) {
    quizQuestions = parseQuestionsFromRawText(defaultQuizRawTemplate);
  }
  const countEl = document.getElementById('launchModalQuestionCount');
  if (countEl) countEl.innerText = `${quizQuestions.length} Soru Hazır`;
  selectLaunchDuration(quizDuration || 30);
  document.getElementById('quizLaunchModal').classList.remove('hidden');
}

function closeQuizLaunchModal() {
  document.getElementById('quizLaunchModal').classList.add('hidden');
}

function selectLaunchDuration(duration) {
  selectedQuizLaunchDuration = parseInt(duration) || 30;
  const btns = document.querySelectorAll('.quiz-dur-btn');
  btns.forEach(btn => {
    const dur = parseInt(btn.getAttribute('data-duration'));
    if (dur === selectedQuizLaunchDuration) {
      btn.className = "quiz-dur-btn py-2 px-1 rounded-xl text-xs font-black border transition border-emerald-500 bg-emerald-600 text-white shadow-lg shadow-emerald-950";
    } else {
      btn.className = "quiz-dur-btn py-2 px-1 rounded-xl text-xs font-black border transition border-slate-700 bg-slate-950 text-slate-300 hover:border-emerald-500";
    }
  });
}

function confirmAndLaunchQuiz() {
  quizDuration = selectedQuizLaunchDuration;
  const editorSelect = document.getElementById('quizTimerSelect');
  if (editorSelect) editorSelect.value = String(quizDuration);
  closeQuizLaunchModal();
  startLiveQuizFromInstructor();
}

function startLiveQuizFromInstructor() {
  if (!isInstructor) return;
  if (isAnotherPeerRunningQuiz()) {
    showToast(`Şu anda ${activeQuizMeta.hostName || 'başka bir eğitmen'} canlı test yürütüyor.`);
    return;
  }
  if (quizQuestions.length === 0) {
    quizQuestions = parseQuestionsFromRawText(defaultQuizRawTemplate);
  }
  const quizId = `quiz_${Date.now()}_${Math.random().toString(36).slice(2, 7)}`;
  const nowTs = Date.now();
  activeQuizMeta = {
    quizId,
    hostPeerId: myPeerId,
    hostName: currentUserName || "Eğitmen",
    startedAt: nowTs,
    questionStartedAt: nowTs
  };
  if (!quizAuthor || quizAuthor === "Eğitmen") {
    quizAuthor = currentUserName || "Eğitmen";
  }
  currentQuizIndex = 0;
  userQuizScore = 0;
  userAnswers = {};
  remoteParticipantAnswers = {};
  activeQuizLiveStatus = 'question';

  // Hem masaüstü hem telefonda eğitmen masasını kapat ki test tam ekran engelsiz açılsın
  closeInstructorPanel();
  updateQuizOwnerControlsUI();

  switchMainView('quiz', true);
  publishRoomBroadcast({
    action: 'QUIZ_START',
    quizId,
    hostPeerId: myPeerId,
    hostName: activeQuizMeta.hostName,
    startedAt: nowTs,
    questionStartedAt: nowTs,
    duration: quizDuration,
    index: 0,
    author: quizAuthor,
    questions: quizQuestions
  }, 1);
  publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() }, 1);
  showToast(`Değerlendirme testi başlatıldı ve tüm sınıfa senkronize edildi! Süre: ${quizDuration} sn.`);
}

function startQuizTimer(initialRemainingSec = null) {
  stopQuizTimer();
  const startSec = (typeof initialRemainingSec === 'number' && initialRemainingSec > 0)
    ? Math.min(quizDuration, Math.max(1, Math.round(initialRemainingSec)))
    : quizDuration;
  quizTimerRemaining = startSec;
  const secEl = document.getElementById('quizTimerSeconds');
  if (secEl) {
    secEl.innerText = `${quizTimerRemaining}s`;
    secEl.className = "font-mono text-amber-300 font-black text-sm sm:text-base";
  }

  quizTimerInterval = setInterval(() => {
    quizTimerRemaining--;
    if (secEl) {
      secEl.innerText = `${Math.max(0, quizTimerRemaining)}s`;
      if (quizTimerRemaining <= 5) {
        secEl.className = "font-mono text-rose-500 font-black text-sm sm:text-base animate-pulse";
      }
    }
    if (quizTimerRemaining <= 0) {
      stopQuizTimer();
      if (isCurrentQuizOwner()) {
        if (!isAnswerRevealed) {
          revealAnswer();
          showToast("Süre doldu! Doğru cevap gösteriliyor, sıradaki soruya geçilecek...");
        }
        // Süre bitince 3.2 saniye sonra kendiliğinden sonraki soruya geç (son soruda otomatik sıralamayı açar)
        if (quizAutoAdvanceTimer) clearTimeout(quizAutoAdvanceTimer);
        quizAutoAdvanceTimer = setTimeout(() => {
          quizAutoAdvanceTimer = null;
          if (activeQuizLiveStatus === 'question' && currentMainView === 'quiz' && isCurrentQuizOwner()) {
            nextQuizQuestion();
          }
        }, 3200);
      } else if (!isAnswerRevealed) {
        setTimeout(() => {
          if (!isAnswerRevealed) {
            revealAnswer(true);
            showToast("Süre doldu! Doğru cevap gösteriliyor.");
          }
        }, 1500);
      }
    }
  }, 1000);
}

function stopQuizTimer() {
  if (quizTimerInterval) {
    clearInterval(quizTimerInterval);
    quizTimerInterval = null;
  }
  if (quizAutoAdvanceTimer) {
    clearTimeout(quizAutoAdvanceTimer);
    quizAutoAdvanceTimer = null;
  }
}

function handleQuizCloseButtonClick() {
  if (isCurrentQuizOwner()) {
    closeLiveQuiz(false);
    return;
  }
  if (activeQuizLiveStatus === 'finished' || activeQuizLiveStatus === 'idle') {
    stopQuizTimer();
    clearPodiumTimers();
    switchMainView('video', true);
  } else {
    showToast("Devam eden testi yalnızca testi başlatan eğitmen kapatabilir.");
  }
}

function closeLiveQuiz(skipBroadcast = false) {
  if (!skipBroadcast && isAnotherPeerRunningQuiz()) {
    showToast(`Testi yalnızca başlatan kişi (${activeQuizMeta.hostName || 'Eğitmen'}) kapatabilir.`);
    return;
  }
  const closingQuizId = activeQuizMeta && activeQuizMeta.quizId;
  const wasOwner = isCurrentQuizOwner();
  stopQuizTimer();
  clearPodiumTimers();
  activeQuizLiveStatus = 'idle';
  activeQuizMeta = null;
  enableQuizFooterMode(false);
  updateQuizOwnerControlsUI();
  switchMainView('video', true);
  if (!skipBroadcast && wasOwner) {
    publishRoomBroadcast({ action: 'QUIZ_CLOSE', quizId: closingQuizId, hostPeerId: myPeerId }, 1);
    publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() }, 1);
    showToast("Değerlendirme testi kapatıldı.");
  }
}

// 12.2 ALT KONTROL BARI KÜÇÜLTME & CANLI TEST ŞIKLARI YÖNETİMİ
function enableQuizFooterMode(active) {
  const footerBar = document.getElementById('mainFooterBar');
  const footerOptions = document.getElementById('quizFooterOptionsContainer');

  if (active) {
    if (footerBar) footerBar.classList.add('footer-quiz-mode');
    if (footerOptions) {
      footerOptions.classList.remove('hidden');
      footerOptions.style.display = 'flex';
    }
  } else {
    if (footerBar) footerBar.classList.remove('footer-quiz-mode');
    if (footerOptions) {
      footerOptions.classList.add('hidden');
      footerOptions.style.display = 'none';
      footerOptions.innerHTML = "";
    }
  }
}

function renderFooterQuizOptions(q) {
  const container = document.getElementById('quizFooterOptionsContainer');
  if (!container || !q || !q.options) return;
  container.innerHTML = "";

  const optionColorThemes = {
    'A': { bg: 'bg-red-600 hover:bg-red-500 border-red-400 text-white shadow-red-950/40', icon: '▲' },
    'B': { bg: 'bg-blue-600 hover:bg-blue-500 border-blue-400 text-white shadow-blue-950/40', icon: '◆' },
    'C': { bg: 'bg-amber-500 hover:bg-amber-400 border-amber-300 text-slate-950 shadow-amber-950/40', icon: '●' },
    'D': { bg: 'bg-emerald-600 hover:bg-emerald-500 border-emerald-400 text-white shadow-emerald-950/40', icon: '■' },
    'E': { bg: 'bg-purple-600 hover:bg-purple-500 border-purple-400 text-white shadow-purple-950/40', icon: '★' }
  };

  for (const [key, text] of Object.entries(q.options)) {
    const theme = optionColorThemes[key] || { bg: 'bg-slate-800 text-white border-slate-600', icon: key };
    const btn = document.createElement('button');
    btn.id = `footerOptBtn-${key}`;
    btn.onclick = () => selectQuizOption(key);
    btn.className = `flex-1 min-w-[52px] sm:min-w-[70px] max-w-[130px] py-1.5 sm:py-2 px-1 sm:px-2 rounded-xl border-2 ${theme.bg} font-black flex items-center justify-center gap-1 sm:gap-1.5 transition transform active:scale-95 shadow-md shrink-0`;
    btn.title = `${key}: ${text}`;
    btn.innerHTML = `
      <span class="w-5 h-5 sm:w-6 sm:h-6 rounded-md bg-black/25 flex items-center justify-center text-xs sm:text-sm font-black shrink-0">${theme.icon}</span>
      <span class="text-xs sm:text-sm font-black">${key}</span>
    `;
    container.appendChild(btn);
  }
}

function renderQuizQuestion(index, customRemainingSec = null) {
  if (index >= quizQuestions.length) {
    showQuizResults();
    return;
  }

  const q = quizQuestions[index];
  isAnswerRevealed = false;

  // Test odak modunda kontroller sol dikey panelde olduğu için alt bar tekrarlı şık satırını kapalı tut
  enableQuizFooterMode(false);
  updateQuizOwnerControlsUI();

  document.getElementById('quizCard').classList.remove('hidden');
  document.getElementById('quizOptionsGrid').classList.remove('hidden');
  document.getElementById('quizStatsScreen').classList.add('hidden');
  document.getElementById('quizExplanationBox').classList.add('hidden');

  document.getElementById('quizQuestionBadge').innerText = `Soru ${index + 1} / ${quizQuestions.length}`;
  document.getElementById('quizScoreDisplay').innerText = `${userQuizScore} Puan`;

  // Soruları Hazırlayan Adı
  const authorTextEl = document.getElementById('quizAuthorText');
  if (authorTextEl) {
    authorTextEl.innerText = "Hazırlayan: " + (quizAuthor || (activeQuizMeta && activeQuizMeta.hostName) || currentUserName || "Eğitmen");
  }

  // Soru Süresi Başlat
  startQuizTimer(customRemainingSec);

  document.getElementById('quizPremise').innerText = q.premise || "Aşağıdaki soruyu dikkatle okuyunuz:";
  document.getElementById('quizStem').innerText = q.stem;
  document.getElementById('quizExplanationText').innerText = q.explanation || "Bu soru için ek açıklama bulunmuyor.";

  const grid = document.getElementById('quizOptionsGrid');
  grid.innerHTML = "";

  const optionColorThemes = {
    'A': { bg: 'bg-red-600 hover:bg-red-500 border-red-400 text-white', icon: '▲' },
    'B': { bg: 'bg-blue-600 hover:bg-blue-500 border-blue-400 text-white', icon: '◆' },
    'C': { bg: 'bg-amber-500 hover:bg-amber-400 border-amber-300 text-slate-950', icon: '●' },
    'D': { bg: 'bg-emerald-600 hover:bg-emerald-500 border-emerald-400 text-white', icon: '■' },
    'E': { bg: 'bg-purple-600 hover:bg-purple-500 border-purple-400 text-white', icon: '★' }
  };

  const entries = Object.entries(q.options || {});
  const totalOpts = entries.length;
  entries.forEach(([key, text], idx) => {
    const theme = optionColorThemes[key] || { bg: 'bg-slate-800 text-white border-slate-600', icon: key };
    const isLastOdd = (totalOpts % 2 === 1) && (idx === totalOpts - 1);
    const spanCls = isLastOdd ? 'sm:col-span-2' : '';
    const btn = document.createElement('button');
    btn.id = `optBtn-${key}`;
    btn.dataset.spanCls = spanCls;
    btn.onclick = () => selectQuizOption(key);
    btn.className = `${spanCls} p-2.5 sm:p-4 rounded-2xl border-2 ${theme.bg} font-extrabold flex items-center gap-2 sm:gap-3 text-left transition transform active:scale-95 shadow-xl min-w-0 min-h-0`;
    btn.innerHTML = `
      <span class="w-6 h-6 sm:w-8 sm:h-8 rounded-xl bg-black/25 flex items-center justify-center text-sm sm:text-lg font-black shrink-0">${escapeHtml(theme.icon)}</span>
      <div class="flex-1 min-w-0 text-xs sm:text-base leading-snug break-words">
        <span class="font-black">${escapeHtml(key)})</span> ${escapeHtml(text)}
      </div>
      <span id="optCheck-${escapeHtml(key)}" class="hidden text-base sm:text-xl font-black shrink-0"></span>
    `;
    grid.appendChild(btn);
  });

  if (userAnswers[index]) {
    const chosenBtn = document.getElementById(`optBtn-${userAnswers[index]}`);
    if (chosenBtn) chosenBtn.classList.add('ring-4', 'ring-white');
  }

  requestAnimationFrame(() => {
    fitQuizToViewport();
  });
}

function selectQuizOption(key) {
  if (isAnswerRevealed) return;
  userAnswers[currentQuizIndex] = key;
  const q = quizQuestions[currentQuizIndex];

  for (const optKey of Object.keys(q.options)) {
    const b = document.getElementById(`optBtn-${optKey}`);
    if (b) b.classList.remove('ring-4', 'ring-white', 'scale-[1.02]');

    const fb = document.getElementById(`footerOptBtn-${optKey}`);
    if (fb) fb.classList.remove('ring-4', 'ring-white', 'scale-105');
  }

  const selectedBtn = document.getElementById(`optBtn-${key}`);
  if (selectedBtn) {
    selectedBtn.classList.add('ring-4', 'ring-white', 'scale-[1.02]');
  }

  const selectedFooterBtn = document.getElementById(`footerOptBtn-${key}`);
  if (selectedFooterBtn) {
    selectedFooterBtn.classList.add('ring-4', 'ring-white', 'scale-105');
  }

  showToast(`${key} şıkkını işaretlediniz. Doğru cevap bekleniyor.`);

  // Test sahibine ve sınıfa canlı yanıtı güvenilir (QoS 1) ilet
  publishRoomBroadcast({
    action: 'QUIZ_ANSWER',
    quizId: activeQuizMeta && activeQuizMeta.quizId,
    user: currentUserName,
    option: key,
    qIndex: currentQuizIndex
  }, 1);
}

function revealAnswer(skipBroadcast = false) {
  if (!skipBroadcast && !isCurrentQuizOwner()) {
    showToast("Cevabı yalnızca testi başlatan kişi açabilir.");
    return;
  }
  if (isAnswerRevealed) return;
  stopQuizTimer();
  const q = quizQuestions[currentQuizIndex];
  if (!q) return;
  isAnswerRevealed = true;
  const userChoice = userAnswers[currentQuizIndex];

  for (const optKey of Object.keys(q.options)) {
    const btn = document.getElementById(`optBtn-${optKey}`);
    const check = document.getElementById(`optCheck-${optKey}`);
    const fb = document.getElementById(`footerOptBtn-${optKey}`);

    if (optKey === q.answer) {
      if (btn) {
        const spanCls = btn.dataset.spanCls || '';
        btn.className = `${spanCls} p-2.5 sm:p-4 rounded-2xl border-4 border-emerald-400 bg-emerald-700 text-white font-black flex items-center gap-2 sm:gap-3 text-left shadow-2xl ring-2 ring-emerald-300 min-w-0 min-h-0`;
      }
      if (check) {
        check.className = "text-base sm:text-xl text-emerald-200 block shrink-0";
        check.innerHTML = '<i class="fa-solid fa-circle-check"></i>';
      }
      if (fb) {
        fb.className = "flex-1 min-w-[52px] sm:min-w-[70px] max-w-[130px] py-1.5 sm:py-2 px-1 sm:px-2 rounded-xl border-2 border-emerald-300 bg-emerald-600 text-white font-black flex items-center justify-center gap-1 sm:gap-1.5 shadow-lg ring-4 ring-emerald-300 scale-105 shrink-0";
      }
    } else {
      if (btn) btn.classList.add('opacity-40');
      if (fb) fb.classList.add('opacity-30');
    }
  }

  const wasCorrect = Boolean(userChoice === q.answer);
  let computedScore = 0;
  quizQuestions.forEach((item, idx) => {
    if ((idx < currentQuizIndex || (idx === currentQuizIndex && isAnswerRevealed)) && userAnswers[idx] === item.answer) {
      computedScore += 100;
    }
  });
  userQuizScore = computedScore;
  document.getElementById('quizScoreDisplay').innerText = `${userQuizScore} Puan`;

  if (wasCorrect) {
    showToast("Tebrikler! Doğru cevap verdiniz (+100 Puan).");
  } else if (userChoice) {
    showToast(`Cevap ${q.answer} olmalıydı.`);
  }

  document.getElementById('quizExplanationBox').classList.remove('hidden');
  requestAnimationFrame(fitQuizToViewport);

  if (!skipBroadcast && isCurrentQuizOwner()) {
    publishRoomBroadcast({
      action: 'QUIZ_REVEAL',
      quizId: activeQuizMeta && activeQuizMeta.quizId,
      hostPeerId: myPeerId,
      index: currentQuizIndex
    }, 1);
  }
}

function nextQuizQuestion() {
  if (!isCurrentQuizOwner()) {
    showToast("Soruları yalnızca testi başlatan kişi ilerletebilir.");
    return;
  }
  stopQuizTimer();
  if (currentQuizIndex + 1 < quizQuestions.length) {
    currentQuizIndex++;
    activeQuizLiveStatus = 'question';
    if (activeQuizMeta) activeQuizMeta.questionStartedAt = Date.now();
    renderQuizQuestion(currentQuizIndex);
    publishRoomBroadcast({
      action: 'QUIZ_NEXT',
      quizId: activeQuizMeta && activeQuizMeta.quizId,
      hostPeerId: myPeerId,
      index: currentQuizIndex,
      duration: quizDuration
    }, 1);
    publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() }, 1);
  } else {
    activeQuizLiveStatus = 'finished';
    const allAnswersMap = { ...remoteParticipantAnswers, [currentUserName]: { ...userAnswers } };
    publishRoomBroadcast({
      action: 'QUIZ_FINISH',
      quizId: activeQuizMeta && activeQuizMeta.quizId,
      hostPeerId: myPeerId,
      allAnswersMap
    }, 1);
    publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() }, 1);
    showQuizResults();
  }
}

let podiumRevealTimers = [];
function clearPodiumTimers() {
  podiumRevealTimers.forEach(t => clearTimeout(t));
  podiumRevealTimers = [];
}

function playPodiumSound(rank) {
  try {
    const ctx = ensureAudioContextReady();
    if (!ctx) return;
    const playTone = (freq, startOffset, dur, vol = 0.14, type = 'triangle') => {
      const osc = ctx.createOscillator();
      const gain = ctx.createGain();
      osc.type = type;
      osc.frequency.setValueAtTime(freq, ctx.currentTime + startOffset);
      gain.gain.setValueAtTime(0.001, ctx.currentTime + startOffset);
      gain.gain.exponentialRampToValueAtTime(vol, ctx.currentTime + startOffset + 0.02);
      gain.gain.exponentialRampToValueAtTime(0.001, ctx.currentTime + startOffset + dur);
      osc.connect(gain);
      gain.connect(ctx.destination);
      osc.start(ctx.currentTime + startOffset);
      osc.stop(ctx.currentTime + startOffset + dur + 0.03);
    };

    if (rank === 3) {
      playTone(329.63, 0.0, 0.16, 0.12); // E4
      playTone(415.30, 0.11, 0.22, 0.14); // G#4
      playTone(493.88, 0.22, 0.30, 0.15); // B4
    } else if (rank === 2) {
      playTone(369.99, 0.0, 0.16, 0.13); // F#4
      playTone(466.16, 0.10, 0.18, 0.15); // A#4
      playTone(554.37, 0.20, 0.22, 0.16); // C#5
      playTone(739.99, 0.30, 0.36, 0.17); // F#5
    } else if (rank === 1) {
      // Altın Şampiyon Fanfarı
      playTone(523.25, 0.00, 0.14, 0.16, 'triangle'); // C5
      playTone(659.25, 0.11, 0.14, 0.16, 'triangle'); // E5
      playTone(783.99, 0.22, 0.16, 0.17, 'triangle'); // G5
      playTone(1046.50, 0.34, 0.55, 0.20, 'triangle'); // C6
      playTone(523.25, 0.34, 0.55, 0.10, 'sine');
      playTone(783.99, 0.34, 0.55, 0.10, 'sine');
    } else {
      playTone(587.33, 0.0, 0.16, 0.10, 'sine');
      playTone(880.00, 0.10, 0.26, 0.12, 'sine');
    }
  } catch (e) {}
}

function spawnPodiumConfetti() {
  const layer = document.getElementById('podiumConfettiLayer');
  if (!layer) return;
  layer.innerHTML = '';
  const colors = ['#FACC15', '#0074C8', '#75A7CA', '#34D399', '#F472B6', '#FFFFFF'];
  for (let i = 0; i < 28; i++) {
    const dot = document.createElement('span');
    dot.className = 'podium-confetti-dot';
    dot.style.left = `${Math.round(Math.random() * 96 + 2)}%`;
    dot.style.top = `${Math.round(Math.random() * 18)}%`;
    dot.style.backgroundColor = colors[i % colors.length];
    dot.style.animationDelay = `${(Math.random() * 0.55).toFixed(2)}s`;
    layer.appendChild(dot);
  }
}

function buildPodiumSlotHtml(item, rank) {
  const isFirst = rank === 1;
  const isSecond = rank === 2;
  const heightCls = isFirst ? 'min-h-[165px] sm:min-h-[195px]' : (isSecond ? 'min-h-[132px] sm:min-h-[155px]' : 'min-h-[112px] sm:min-h-[132px]');
  const cardTheme = isFirst
    ? 'bg-gradient-to-b from-amber-500/30 via-amber-600/20 to-[#02152B] border-2 border-amber-400 shadow-2xl shadow-amber-500/25'
    : (isSecond
      ? 'bg-gradient-to-b from-slate-300/20 via-[#073363]/70 to-[#02152B] border-2 border-slate-300/70 shadow-xl'
      : 'bg-gradient-to-b from-orange-500/20 via-[#073363]/70 to-[#02152B] border-2 border-orange-400/60 shadow-xl');
  const medalIcon = isFirst ? '🥇' : (isSecond ? '🥈' : '🥉');
  const badgeColor = isFirst ? 'bg-amber-400 text-slate-950' : (isSecond ? 'bg-slate-200 text-slate-900' : 'bg-orange-400 text-slate-950');

  return `
    <div class="podium-card-reveal ${cardTheme} ${heightCls} rounded-2xl p-2.5 sm:p-3.5 flex flex-col items-center justify-between text-center relative">
      <div class="flex flex-col items-center w-full">
        ${isFirst ? '<div class="crown-float text-2xl sm:text-3xl mb-0.5">👑</div>' : ''}
        <div class="text-xl sm:text-2xl leading-none mb-1">${medalIcon}</div>
        <div class="text-xs sm:text-sm font-black text-white truncate w-full px-1" title="${escapeHtml(item.name)}">${escapeHtml(item.name)}</div>
        ${item.isSelf ? '<span class="mt-0.5 bg-amber-400 text-slate-950 text-[9px] font-black px-1.5 py-0.2 rounded-full">SİZ</span>' : ''}
      </div>
      <div class="w-full mt-2 pt-1.5 border-t border-white/10">
        <div class="${badgeColor} font-black text-[11px] sm:text-xs px-2 py-0.5 rounded-lg inline-block mb-1">${item.score} Puan</div>
        <div class="text-[10px] text-[#A9CDE6] font-bold">%${item.percent} Başarı</div>
      </div>
    </div>
  `;
}

function skipPodiumToFullList() {
  clearPodiumTimers();
  const podiumBox = document.getElementById('quizPodiumShowcase');
  const fullBox = document.getElementById('quizFullListSection');
  if (podiumBox) podiumBox.classList.add('hidden');
  if (fullBox) fullBox.classList.remove('hidden');
  playPodiumSound(0);
}

function replayQuizPodium() {
  startQuizPodiumSequence();
}

function startQuizPodiumSequence() {
  clearPodiumTimers();
  const podiumBox = document.getElementById('quizPodiumShowcase');
  const fullBox = document.getElementById('quizFullListSection');
  const slotsEl = document.getElementById('quizPodiumSlots');
  const subEl = document.getElementById('podiumStatusSubtitle');

  if (!podiumBox || !fullBox || !slotsEl || !allParticipantStats || allParticipantStats.length === 0) {
    if (fullBox) fullBox.classList.remove('hidden');
    return;
  }

  podiumBox.classList.remove('hidden');
  fullBox.classList.add('hidden');
  slotsEl.innerHTML = `
    <div id="podiumSlot2" class="flex items-end justify-center min-h-[130px]"></div>
    <div id="podiumSlot1" class="flex items-end justify-center min-h-[165px]"></div>
    <div id="podiumSlot3" class="flex items-end justify-center min-h-[110px]"></div>
  `;
  if (subEl) subEl.innerText = "Dereceler açıklanıyor...";

  const top3 = allParticipantStats.slice(0, 3);
  const steps = [];
  if (top3[2]) steps.push({ rank: 3, item: top3[2], slotId: 'podiumSlot3', delay: 280, label: '3. Sıra açıklandı!' });
  if (top3[1]) steps.push({ rank: 2, item: top3[1], slotId: 'podiumSlot2', delay: top3[2] ? 1150 : 280, label: '2. Sıra açıklandı!' });
  if (top3[0]) steps.push({ rank: 1, item: top3[0], slotId: 'podiumSlot1', delay: top3[1] ? 2100 : 350, label: '🏆 1. Şampiyon açıklandı!' });

  steps.forEach(st => {
    const t = setTimeout(() => {
      const target = document.getElementById(st.slotId);
      if (target) {
        target.innerHTML = buildPodiumSlotHtml(st.item, st.rank);
        target.className = "w-full";
      }
      if (subEl) subEl.innerText = st.label;
      playPodiumSound(st.rank);
      if (st.rank === 1) spawnPodiumConfetti();
    }, st.delay);
    podiumRevealTimers.push(t);
  });

  const lastDelay = steps.length > 0 ? steps[steps.length - 1].delay : 300;
  const doneTimer = setTimeout(() => {
    if (subEl) subEl.innerText = "Tüm sıralama listesi açılıyor...";
    const switchTimer = setTimeout(() => {
      skipPodiumToFullList();
    }, 1600);
    podiumRevealTimers.push(switchTimer);
  }, lastDelay + 700);
  podiumRevealTimers.push(doneTimer);
}

function showQuizResults() {
  activeQuizLiveStatus = 'finished';
  stopQuizTimer();
  enableQuizFooterMode(false);
  document.getElementById('quizCard').classList.add('hidden');
  document.getElementById('quizOptionsGrid').classList.add('hidden');
  const stats = document.getElementById('quizStatsScreen');
  stats.classList.remove('hidden');

  const totalQ = quizQuestions.length;
  let correctCount = 0;
  quizQuestions.forEach((q, idx) => {
    if (userAnswers[idx] === q.answer) correctCount++;
  });
  const wrongCount = totalQ - correctCount;
  const percent = totalQ > 0 ? Math.round((correctCount / totalQ) * 100) : 0;

  const calcStatsForAnswers = (ansMap) => {
    let c = 0;
    quizQuestions.forEach((q, idx) => {
      if (ansMap && ansMap[idx] === q.answer) c++;
    });
    const w = totalQ - c;
    const pct = totalQ > 0 ? Math.round((c / totalQ) * 100) : 0;
    return { correct: c, wrong: w, score: c * 100, percent: pct };
  };

  const usersList = [
    { name: currentUserName, isSelf: true, correct: correctCount, wrong: wrongCount, score: correctCount * 100, percent: percent }
  ];
  userQuizScore = correctCount * 100;
  const addedNames = new Set([currentUserName]);

  for (const [pName, ansMap] of Object.entries(remoteParticipantAnswers)) {
    if (!pName || addedNames.has(pName)) continue;
    addedNames.add(pName);
    const st = calcStatsForAnswers(ansMap);
    usersList.push({
      name: pName,
      isSelf: false,
      correct: st.correct,
      wrong: st.wrong,
      score: st.score,
      percent: st.percent
    });
  }

  // Odada bulunan diğer bağlı katılımcıları da ekle
  roomPeers.forEach(p => {
    if (p && p.name && !addedNames.has(p.name)) {
      addedNames.add(p.name);
      usersList.push({
        name: p.name,
        isSelf: false,
        correct: 0,
        wrong: totalQ,
        score: 0,
        percent: 0
      });
    }
  });

  usersList.sort((a, b) => b.score - a.score);
  usersList.forEach((u, i) => u.rank = i + 1);
  allParticipantStats = usersList;

  currentStatsPage = 0;
  renderStatsPage(0);
  startQuizPodiumSequence();
}

function renderStatsPage(pageIndex) {
  currentStatsPage = pageIndex;
  const PAGE_SIZE = 20;
  const totalUsers = allParticipantStats.length;
  const totalPages = Math.ceil(totalUsers / PAGE_SIZE) || 1;
  const start = pageIndex * PAGE_SIZE;
  const pageItems = allParticipantStats.slice(start, start + PAGE_SIZE);

  const infoText = document.getElementById('statsPageInfoText');
  if (infoText) {
    infoText.innerText = `Sıralama Listesi (${start + 1} - ${Math.min(start + PAGE_SIZE, totalUsers)} / Toplam ${totalUsers} Katılımcı)`;
  }

  // Sayfalama Butonları (Her liste 20'li)
  const pagContainer = document.getElementById('statsPaginationControls');
  if (pagContainer) {
    pagContainer.innerHTML = "";
    if (totalPages > 1) {
      for (let p = 0; p < totalPages; p++) {
        const btn = document.createElement('button');
        const isActive = p === pageIndex;
        btn.className = `px-2.5 py-1 rounded-lg text-xs font-bold transition ${isActive ? 'bg-amber-500 text-slate-950 font-black' : 'bg-slate-800 text-slate-300 hover:text-white'}`;
        btn.innerText = `${p * 20 + 1}-${Math.min((p + 1) * 20, totalUsers)}`;
        btn.onclick = () => renderStatsPage(p);
        pagContainer.appendChild(btn);
      }
    }
  }

  const tbody = document.getElementById('quizStatsTableBody');
  tbody.innerHTML = "";

  pageItems.forEach(item => {
    const tr = document.createElement('tr');
    if (item.isSelf) {
      tr.className = "bg-gradient-to-r from-amber-500/20 via-indigo-900/50 to-amber-500/20 border border-amber-400 text-amber-200 font-black shadow";
      tr.innerHTML = `
        <td class="p-2 sm:p-2.5 text-center font-black text-amber-300 text-sm">#${item.rank}</td>
        <td class="p-2 sm:p-2.5 font-black text-amber-200 max-w-[110px] sm:max-w-[220px]">
          <div class="flex items-center gap-1 min-w-0">
            <i class="fa-solid fa-crown text-amber-400 shrink-0"></i>
            <span class="truncate block min-w-0">${escapeHtml(item.name)}</span>
            <span class="bg-amber-400 text-slate-950 text-[8px] sm:text-[10px] px-1 sm:px-2 py-0.5 rounded-full font-black ml-0.5 shadow shrink-0">SİZ</span>
          </div>
        </td>
        <td class="p-2 sm:p-2.5 text-center text-emerald-400 font-bold">${item.correct}</td>
        <td class="p-2 sm:p-2.5 text-center text-rose-400 font-bold">${item.wrong}</td>
        <td class="p-2 sm:p-2.5 text-center font-black">%${item.percent}</td>
        <td class="p-2 sm:p-2.5 text-right font-black text-amber-300 text-sm">${item.score} P</td>
      `;
    } else {
      tr.className = "hover:bg-slate-900/70 transition";
      tr.innerHTML = `
        <td class="p-2 sm:p-2.5 text-center text-slate-400 font-bold">${item.rank}</td>
        <td class="p-2 sm:p-2.5 text-slate-300 font-bold truncate max-w-[120px] sm:max-w-none">${escapeHtml(item.name)}</td>
        <td class="p-2 sm:p-2.5 text-center text-emerald-400/90">${item.correct ?? 0}</td>
        <td class="p-2 sm:p-2.5 text-center text-rose-400/90">${item.wrong ?? 0}</td>
        <td class="p-2 sm:p-2.5 text-center text-slate-300">%${item.percent ?? 0}</td>
        <td class="p-2 sm:p-2.5 text-right text-slate-300 font-bold">${item.score || 0} P</td>
      `;
    }
    tbody.appendChild(tr);
  });
}

// DİKKAT ÇEKİCİ "SIRALAMAMI GÖR" MODAL KONTROLÜ
function showMyPersonalRankModal() {
  const myStat = allParticipantStats.find(u => u.isSelf) || allParticipantStats[0];
  if (!myStat) return;

  document.getElementById('myRankUserTitle').innerText = currentUserName;
  document.getElementById('myRankPositionBadge').innerText = `${myStat.rank}. Sıradasınız (Toplam ${allParticipantStats.length} Kişi)`;
  document.getElementById('myRankScoreBadge').innerText = `${myStat.score} Puan`;
  document.getElementById('myRankAnswersBadge').innerHTML = `<span class="text-emerald-400">${myStat.correct} Doğru</span> / <span class="text-rose-400">${myStat.wrong} Yanlış</span>`;
  document.getElementById('myRankPercentBadge').innerText = `%${myStat.percent}`;

  document.getElementById('myRankModal').classList.remove('hidden');

  // Tabloda da kullanıcının olduğu 20'li sayfayı aç
  const myPage = Math.floor((myStat.rank - 1) / 20);
  renderStatsPage(myPage);
}

function closeMyRankModal() {
  document.getElementById('myRankModal').classList.add('hidden');
}

function restartQuiz() {
  clearPodiumTimers();
  if (isCurrentQuizOwner()) {
    startLiveQuizFromInstructor();
  } else {
    showToast("Testi yalnızca testi başlatan kişi yeniden başlatabilir.");
  }
}

// 13. BELGE & VİDEO YÜKLEME VE ÇALIŞTIRMA (POWERPOINT .PPTX, PDF, WORD .DOCX, EXCEL .XLSX, GÖRSEL)
let pptxParsedSlides = [];
let currentPptxSlideIndex = 0;
let currentDocObjectUrl = null;
let currentPptxBlobUrls = [];
let activePdfContext = null;
const activePdfRenderPromises = new Map();
const earlySlideChunkBuffer = new Map(); // docId -> Array<payload>
const earlySlideDataBuffer = new Map(); // docId -> Array<payload>
const earlyImageChunkBuffer = new Map(); // docId -> Array<payload>

function revokeCurrentDocUrls() {
  if (currentDocObjectUrl) {
    try { URL.revokeObjectURL(currentDocObjectUrl); } catch (e) {}
    currentDocObjectUrl = null;
  }
  if (currentPptxBlobUrls.length > 0) {
    currentPptxBlobUrls.forEach(u => {
      try { URL.revokeObjectURL(u); } catch (e) {}
    });
    currentPptxBlobUrls = [];
  }
}

function compressImageUrlToDataUrl(srcUrl, maxDim = 920, quality = 0.72, maxChars = 38000) {
  return new Promise((resolve) => {
    const img = new Image();
    img.onload = () => {
      try {
        let w = img.naturalWidth || img.width || 640;
        let h = img.naturalHeight || img.height || 480;
        if (w > maxDim || h > maxDim) {
          const ratio = Math.min(maxDim / w, maxDim / h);
          w = Math.max(1, Math.round(w * ratio));
          h = Math.max(1, Math.round(h * ratio));
        }
        const c = document.createElement('canvas');
        c.width = w;
        c.height = h;
        const cCtx = c.getContext('2d');
        cCtx.fillStyle = '#ffffff';
        cCtx.fillRect(0, 0, w, h);
        cCtx.drawImage(img, 0, 0, w, h);
        let dataUrl = c.toDataURL('image/jpeg', quality);
        if (maxChars && dataUrl.length > maxChars) {
          dataUrl = compressCanvasToBudget(c, maxChars);
        }
        resolve(dataUrl);
      } catch (e) {
        resolve(null);
      }
    };
    img.onerror = () => resolve(null);
    img.src = srcUrl;
  });
}

async function handleFileUpload(event) {
  const file = event && event.target && event.target.files ? event.target.files[0] : null;
  if (!file) return;

  if (!isInstructor) {
    showToast("Sunum açma yetkisi yalnızca eğitmenlere aittir.");
    event.target.value = "";
    return;
  }

  if (isAnotherPeerPresenting()) {
    showToast(`Şu anda ${activeSyncedDocState.presenterName || 'başka bir kullanıcı'} sunum yapıyor. Aynı anda yalnızca bir kişi sunum açabilir.`);
    event.target.value = "";
    return;
  }

  if (isAnotherPeerRunningQuiz()) {
    showToast(`Şu anda ${activeQuizMeta.hostName || 'başka bir eğitmen'} canlı test yürütüyor.`);
    event.target.value = "";
    return;
  }

  clearDocSlideStreamTimers();
  revokeCurrentDocUrls();
  activePdfContext = null;
  activePdfRenderPromises.clear();
  document.getElementById('currentFileName').innerText = file.name;
  const presenter = currentUserName || "Eğitmen";
  const docPres = document.getElementById('docPresenterName');
  if (docPres) docPres.innerText = presenter;
  const fileUrl = URL.createObjectURL(file);
  currentDocObjectUrl = fileUrl;

  document.getElementById('emptyUploadPrompt').classList.add('hidden');
  const transformLayer = document.getElementById('docTransformLayer');
  transformLayer.classList.remove('hidden');

  const pdfFrame = document.getElementById('docPdfFrame');
  const videoEl = document.getElementById('docVideo');
  const imgEl = document.getElementById('docImage');
  const genericCard = document.getElementById('docGenericCard');
  const pptxWrapper = document.getElementById('docPptxWrapper');

  if (videoEl) {
    try { videoEl.pause(); videoEl.removeAttribute('src'); videoEl.load(); } catch (e) {}
    videoEl.classList.add('hidden');
  }
  if (pdfFrame) pdfFrame.classList.add('hidden');
  if (imgEl) imgEl.classList.add('hidden');
  if (genericCard) genericCard.classList.add('hidden');
  if (pptxWrapper) pptxWrapper.classList.add('hidden');
  if (ctx && canvas) ctx.clearRect(0, 0, canvas.width, canvas.height);

  // Sunum / belge yüklenince eğitmen masası yan paneli kendiliğinden kapansın
  if (isInstructor) {
    closeInstructorPanel();
  }

  if (file.name.match(/\.(pptx|ppt)$/i) || file.type.includes('presentation') || file.type.includes('powerpoint')) {
    await openPowerPointPresentation(file);
    event.target.value = "";
    return;
  } else if (file.name.match(/\.docx$/i) || file.type === 'application/vnd.openxmlformats-officedocument.wordprocessingml.document') {
    await openDocxDocumentPresentation(file, presenter);
    event.target.value = "";
    return;
  } else if (file.name.match(/\.(xlsx|xlsm)$/i) || file.type === 'application/vnd.openxmlformats-officedocument.spreadsheetml.sheet') {
    await openExcelDocumentPresentation(file, presenter);
    event.target.value = "";
    return;
  } else if (file.name.match(/\.(txt|md|csv|log|rtf|json|xml|html|htm)$/i) || file.type.startsWith('text/')) {
    await openTextDocumentPresentation(file, presenter);
    event.target.value = "";
    return;
  } else if (file.type === 'application/pdf' || file.name.toLowerCase().endsWith('.pdf')) {
    await openPdfPresentation(file, fileUrl, presenter);
    event.target.value = "";
    return;
  } else if (file.type.startsWith('video/') || file.name.match(/\.(mp4|webm|ogg|mov)$/i)) {
    videoEl.src = fileUrl;
    videoEl.classList.remove('hidden');
    videoEl.play().catch(() => {});
    const docId = createDocId();
    docDrawHistory = [];
    activeSyncedDocState = {
      docId,
      docType: 'generic',
      fileName: file.name + ' (Video Oynatılıyor)',
      presenterPeerId: myPeerId,
      presenterName: presenter,
      lockedAt: Date.now()
    };
    saveDocStateCache(activeSyncedDocState);
    syncDocActionButtonsState(true);
    publishRoomBroadcast({ action: 'DOC_META', docMeta: buildDocMetaFromState(activeSyncedDocState) }, 1);
    publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() }, 1);
    showToast("Video oynatılıyor.");
  } else if (file.type.startsWith('image/') || file.name.match(/\.(png|jpg|jpeg|gif|webp|svg|bmp)$/i)) {
    imgEl.src = fileUrl;
    imgEl.classList.remove('hidden');
    showToast("Görsel yüklendi ve sınıfa aktarılıyor...");
    const compressed = await compressImageUrlToDataUrl(fileUrl, 960, 0.72, 38000);
    const docId = createDocId();
    docDrawHistory = [];
    activeSyncedDocState = {
      docId,
      docType: 'image',
      fileName: file.name,
      presenterPeerId: myPeerId,
      presenterName: presenter,
      lockedAt: Date.now(),
      imageDataUrl: compressed || null
    };
    saveDocStateCache(activeSyncedDocState);
    syncDocActionButtonsState(true);
    publishRoomBroadcast({ action: 'DOC_META', docMeta: buildDocMetaFromState(activeSyncedDocState) }, 1);
    if (compressed) {
      sendDocContentToTarget(null, docId, 0);
    }
    publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() }, 1);
  } else {
    document.getElementById('genericDocName').innerText = file.name;
    genericCard.classList.remove('hidden');
    const docId = createDocId();
    docDrawHistory = [];
    activeSyncedDocState = {
      docId,
      docType: 'generic',
      fileName: file.name,
      presenterPeerId: myPeerId,
      presenterName: presenter,
      lockedAt: Date.now()
    };
    saveDocStateCache(activeSyncedDocState);
    syncDocActionButtonsState(true);
    publishRoomBroadcast({ action: 'DOC_META', docMeta: buildDocMetaFromState(activeSyncedDocState) }, 1);
    publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() }, 1);
    showToast("Belge çalışma masasında aktif edildi.");
  }

  switchMainView('doc', true);
  resetDocView();
  setTimeout(resizeAnnotationCanvas, 300);
  event.target.value = "";
}

function createDocId() {
  return `doc_${Date.now()}_${Math.random().toString(36).slice(2, 7)}`;
}

function getDocCacheStorageKey() {
  return `afet_doc_cache_${connectedRoomKey || getRoomName()}`;
}

function saveDocStateCache(docState) {
  if (!docState || !docState.docId) return;
  try {
    // Yalnızca hafif metin/meta bilgisini veya küçük boyutlu durumu önbellekte tut
    const compact = {
      docId: docState.docId,
      docType: docState.docType,
      fileName: docState.fileName,
      presenterName: docState.presenterName,
      slideIndex: docState.slideIndex || 0,
      totalSlides: Array.isArray(docState.slides) ? docState.slides.length : 0
    };
    sessionStorage.setItem(getDocCacheStorageKey(), JSON.stringify(compact));
  } catch (e) {}
}

function clearDocStateCache() {
  try { sessionStorage.removeItem(getDocCacheStorageKey()); } catch (e) {}
}

function compressCanvasToBudget(sourceCanvas, maxChars = 22000) {
  let quality = 0.74;
  let dataUrl = sourceCanvas.toDataURL('image/jpeg', quality);
  while (dataUrl.length > maxChars && quality > 0.28) {
    quality -= 0.12;
    dataUrl = sourceCanvas.toDataURL('image/jpeg', quality);
  }
  if (dataUrl.length > maxChars) {
    const scale = Math.max(0.45, Math.sqrt(maxChars / dataUrl.length));
    const tmp = document.createElement('canvas');
    tmp.width = Math.max(240, Math.round(sourceCanvas.width * scale));
    tmp.height = Math.max(160, Math.round(sourceCanvas.height * scale));
    const tmpCtx = tmp.getContext('2d');
    tmpCtx.fillStyle = '#ffffff';
    tmpCtx.fillRect(0, 0, tmp.width, tmp.height);
    tmpCtx.drawImage(sourceCanvas, 0, 0, tmp.width, tmp.height);
    dataUrl = tmp.toDataURL('image/jpeg', 0.56);
  }
  return dataUrl;
}

function compressImageDataToBudget(srcUrl, maxDim = 540, maxChars = 22000) {
  return new Promise((resolve) => {
    const img = new Image();
    img.onload = () => {
      try {
        let w = img.naturalWidth || img.width || 640;
        let h = img.naturalHeight || img.height || 480;
        if (w > maxDim || h > maxDim) {
          const ratio = Math.min(maxDim / w, maxDim / h);
          w = Math.max(1, Math.round(w * ratio));
          h = Math.max(1, Math.round(h * ratio));
        }
        const c = document.createElement('canvas');
        c.width = w;
        c.height = h;
        const cCtx = c.getContext('2d');
        cCtx.fillStyle = '#ffffff';
        cCtx.fillRect(0, 0, w, h);
        cCtx.drawImage(img, 0, 0, w, h);
        resolve(compressCanvasToBudget(c, maxChars));
      } catch (e) {
        resolve(null);
      }
    };
    img.onerror = () => resolve(null);
    img.src = srcUrl;
  });
}

let incomingSlideChunks = new Map();

function buildDocMetaFromState(docState) {
  if (!docState) return null;
  let firstSlide = null;
  let slideOutlines = null;
  if (docState.docType === 'pptx' && Array.isArray(docState.slides)) {
    const idx = Math.max(0, Math.min(docState.slides.length - 1, Number(docState.slideIndex) || 0));
    const candidate = docState.slides[idx];
    if (candidate && !candidate._renderingLocalPdf) {
      const sLen = JSON.stringify(candidate).length;
      if (sLen <= 20000) firstSlide = { index: idx, slide: candidate };
    }
    slideOutlines = docState.slides.slice(0, 60).map((s, i) => ({
      slideNumber: (s && s.slideNumber) || (i + 1),
      title: String((s && s.title) || `Slayt ${i + 1}`).slice(0, 80),
      paragraphs: (s && Array.isArray(s.paragraphs)) ? s.paragraphs.slice(0, 4).map(p => String(p).slice(0, 120)) : [],
      hasImages: Boolean(s && (s._renderingLocalPdf || (Array.isArray(s.images) && s.images.length > 0)))
    }));
  }
  return {
    docId: docState.docId || createDocId(),
    docType: docState.docType,
    fileName: docState.fileName,
    presenterPeerId: docState.presenterPeerId || myPeerId,
    presenterName: docState.presenterName || currentUserName || 'Eğitmen',
    lockedAt: Number(docState.lockedAt) || Date.now(),
    totalSlides: Array.isArray(docState.slides) ? docState.slides.length : (Number(docState.totalSlides) || 0),
    slideIndex: Number(docState.slideIndex) || 0,
    slideOutlines,
    hasImage: Boolean(docState.docType === 'image' && docState.imageDataUrl),
    firstSlide,
    drawHistory: Array.isArray(docDrawHistory) ? docDrawHistory.slice(-140) : []
  };
}

let docSlideStreamTimers = [];
function clearDocSlideStreamTimers() {
  docSlideStreamTimers.forEach(t => clearTimeout(t));
  docSlideStreamTimers = [];
}

function sendSingleSlideToTarget(targetPeerId, docId, slideIdx, baseDelayMs = 0) {
  if (!isCurrentDocOwner() || !activeSyncedDocState || activeSyncedDocState.docId !== docId) return;
  if (activeSyncedDocState.docType !== 'pptx' || !Array.isArray(activeSyncedDocState.slides)) return;

  const total = activeSyncedDocState.slides.length;
  if (slideIdx < 0 || slideIdx >= total) return;
  const sl = activeSyncedDocState.slides[slideIdx];
  if (!sl || sl._renderingLocalPdf) return;

  const sendFn = targetPeerId
    ? (msg) => publishDirectToPeer(targetPeerId, msg, 1)
    : (msg) => publishRoomBroadcast(msg, 1);

  const cleanPayloadSlide = {
    slideNumber: sl.slideNumber || (slideIdx + 1),
    title: sl.title || `Slayt ${slideIdx + 1}`,
    paragraphs: Array.isArray(sl.paragraphs) ? sl.paragraphs : [],
    images: Array.isArray(sl.images) ? sl.images : []
  };
  const slideJson = JSON.stringify(cleanPayloadSlide);
  const chunkSize = 12000;

  if (slideJson.length <= 13500) {
    const t = setTimeout(() => {
      if (!isCurrentDocOwner() || !activeSyncedDocState || activeSyncedDocState.docId !== docId) return;
      sendFn({
        action: 'DOC_SLIDE_DATA',
        docId,
        presenterPeerId: myPeerId,
        slideIndex: slideIdx,
        totalSlides: total,
        slide: cleanPayloadSlide
      });
    }, baseDelayMs);
    docSlideStreamTimers.push(t);
  } else {
    const totalChunks = Math.ceil(slideJson.length / chunkSize);
    for (let cIdx = 0; cIdx < totalChunks; cIdx++) {
      const chunkData = slideJson.slice(cIdx * chunkSize, (cIdx + 1) * chunkSize);
      const t = setTimeout(() => {
        if (!isCurrentDocOwner() || !activeSyncedDocState || activeSyncedDocState.docId !== docId) return;
        sendFn({
          action: 'DOC_SLIDE_CHUNK',
          docId,
          presenterPeerId: myPeerId,
          slideIndex: slideIdx,
          totalSlides: total,
          chunkIndex: cIdx,
          totalChunks,
          data: chunkData
        });
      }, baseDelayMs + cIdx * 28);
      docSlideStreamTimers.push(t);
    }
  }
}

function sendDocContentToTarget(targetPeerId, docId, preferredIndex = 0) {
  if (!isCurrentDocOwner() || !activeSyncedDocState) return;
  if (docId && activeSyncedDocState.docId && activeSyncedDocState.docId !== docId) return;

  const activeDocId = activeSyncedDocState.docId;
  const sendFn = targetPeerId
    ? (msg) => publishDirectToPeer(targetPeerId, msg, 1)
    : (msg) => publishRoomBroadcast(msg, 1);

  if (activeSyncedDocState.docType === 'pptx' && Array.isArray(activeSyncedDocState.slides)) {
    const total = activeSyncedDocState.slides.length;
    if (total === 0) return;

    const safePref = Math.max(0, Math.min(total - 1, Number(preferredIndex) || 0));
    if (!targetPeerId) clearDocSlideStreamTimers();

    // 1. Önce aktif slaydı 0ms gecikmeyle anında QoS-1 güvenilir paketle gönder (tüm slaytları aynı anda yığıp düşürme!)
    sendSingleSlideToTarget(targetPeerId, activeDocId, safePref, 0);

    // 2. Yakın komşu slaytları (ileri / geri) hafif aralıklı olarak arka planda önbelleğe ısıt
    const neighbors = [];
    if (safePref + 1 < total) neighbors.push(safePref + 1);
    if (safePref - 1 >= 0) neighbors.push(safePref - 1);
    if (safePref + 2 < total) neighbors.push(safePref + 2);

    neighbors.forEach((nIdx, step) => {
      sendSingleSlideToTarget(targetPeerId, activeDocId, nIdx, 260 * (step + 1));
    });
  } else if (activeSyncedDocState.docType === 'image' && activeSyncedDocState.imageDataUrl) {
    const full = activeSyncedDocState.imageDataUrl;
    const chunkSize = 12000;
    const totalChunks = Math.max(1, Math.ceil(full.length / chunkSize));
    for (let cIdx = 0; cIdx < totalChunks; cIdx++) {
      const chunk = full.slice(cIdx * chunkSize, (cIdx + 1) * chunkSize);
      const timer = setTimeout(() => {
        if (!isCurrentDocOwner() || !activeSyncedDocState || activeSyncedDocState.docId !== activeDocId) return;
        sendFn({
          action: 'DOC_IMAGE_CHUNK',
          docId: activeDocId,
          presenterPeerId: myPeerId,
          fileName: activeSyncedDocState.fileName,
          presenterName: activeSyncedDocState.presenterName,
          chunkIndex: cIdx,
          totalChunks,
          data: chunk
        });
      }, cIdx * 28);
      docSlideStreamTimers.push(timer);
    }
  }
}

let lastSlideRequestAt = 0;
function requestDocSlidesFromRoom(docId, preferredIndex = 0) {
  if (isCurrentDocOwner()) return;
  const now = Date.now();
  if (now - lastSlideRequestAt < 750) return;
  lastSlideRequestAt = now;
  const reqPayload = {
    action: 'REQUEST_DOC_SLIDES',
    peer: getMyPeerProfile(),
    docId: docId || (activeSyncedDocState && activeSyncedDocState.docId) || null,
    preferredIndex: Number(preferredIndex) || 0
  };
  const ownerPid = activeSyncedDocState && activeSyncedDocState.presenterPeerId;
  if (ownerPid && ownerPid !== myPeerId) {
    publishDirectToPeer(ownerPid, reqPayload, 1);
  } else {
    publishRoomBroadcast(reqPayload, 1);
  }
}

async function openDocxDocumentPresentation(file, presenter) {
  const pptxWrapper = document.getElementById('docPptxWrapper');
  const titleText = document.getElementById('pptxTitleText');
  if (pptxWrapper) pptxWrapper.classList.remove('hidden');
  if (titleText) titleText.innerText = file.name;
  try {
    if (!window.JSZip) throw new Error("JSZip yok");
    const zip = await JSZip.loadAsync(file);
    const docXml = zip.files['word/document.xml'];
    if (!docXml) throw new Error("Word içeriği bulunamadı");
    const xmlText = await docXml.async('string');
    const xmlDoc = new DOMParser().parseFromString(xmlText, 'text/xml');
    const pNodes = Array.from(xmlDoc.getElementsByTagName('*')).filter(n => n.localName === 'p');
    const allLines = [];
    pNodes.forEach(pNode => {
      const texts = Array.from(pNode.getElementsByTagName('*')).filter(n => n.localName === 't').map(t => t.textContent || '');
      const joined = texts.join('').trim();
      if (joined) allLines.push(joined);
    });
    if (allLines.length === 0) {
      const tNodes = Array.from(xmlDoc.getElementsByTagName('*')).filter(n => n.localName === 't').map(t => (t.textContent || '').trim()).filter(Boolean);
      if (tNodes.length > 0) allLines.push(tNodes.join(' '));
    }
    buildPaginatedTextDocSlides(file.name, presenter, allLines);
  } catch (err) {
    console.warn("DOCX ayrıştırma yedeğine geçiliyor:", err);
    buildPaginatedTextDocSlides(file.name, presenter, [
      `Word Belgesi: ${file.name} (${Math.max(1, Math.round(file.size / 1024))} KB)`,
      "Bu Word belgesi doğrudan düzenlenebilir metin içermiyor veya korumalı biçimde.",
      "Üzerinde canlı çizim araçlarını kullanabilir ya da PDF olarak dışa aktarıp yükleyebilirsiniz."
    ]);
  }
}

async function openExcelDocumentPresentation(file, presenter) {
  const pptxWrapper = document.getElementById('docPptxWrapper');
  const titleText = document.getElementById('pptxTitleText');
  if (pptxWrapper) pptxWrapper.classList.remove('hidden');
  if (titleText) titleText.innerText = file.name;
  try {
    if (!window.JSZip) throw new Error("JSZip yok");
    const zip = await JSZip.loadAsync(file);
    const sharedStrings = [];
    if (zip.files['xl/sharedStrings.xml']) {
      const ssXml = await zip.files['xl/sharedStrings.xml'].async('string');
      const ssDoc = new DOMParser().parseFromString(ssXml, 'text/xml');
      const siNodes = Array.from(ssDoc.getElementsByTagName('*')).filter(n => n.localName === 'si');
      siNodes.forEach(si => {
        const txt = Array.from(si.getElementsByTagName('*')).filter(n => n.localName === 't').map(t => t.textContent || '').join('');
        sharedStrings.push(txt);
      });
    }
    const sheetPaths = Object.keys(zip.files)
      .filter(p => /^xl\/worksheets\/sheet\d+\.xml$/i.test(p))
      .sort();
    const lines = [];
    for (let sIdx = 0; sIdx < Math.min(sheetPaths.length, 5); sIdx++) {
      const shXml = await zip.files[sheetPaths[sIdx]].async('string');
      const shDoc = new DOMParser().parseFromString(shXml, 'text/xml');
      if (sheetPaths.length > 1) lines.push(`[Sayfa ${sIdx + 1}]`);
      const rows = Array.from(shDoc.getElementsByTagName('*')).filter(n => n.localName === 'row');
      rows.slice(0, 120).forEach(row => {
        const cells = Array.from(row.childNodes).filter(n => n.localName === 'c');
        const rowVals = [];
        cells.forEach(c => {
          const tAttr = c.getAttribute('t');
          const vNode = Array.from(c.childNodes).find(n => n.localName === 'v');
          const isNode = Array.from(c.childNodes).find(n => n.localName === 'is');
          let val = '';
          if (tAttr === 's' && vNode) {
            val = sharedStrings[parseInt(vNode.textContent || '0', 10)] || '';
          } else if (tAttr === 'inlineStr' && isNode) {
            val = isNode.textContent || '';
          } else if (vNode) {
            val = vNode.textContent || '';
          }
          if (String(val).trim()) rowVals.push(String(val).trim());
        });
        if (rowVals.length > 0) lines.push(rowVals.join('  |  '));
      });
    }
    buildPaginatedTextDocSlides(file.name, presenter, lines);
  } catch (err) {
    console.warn("Excel ayrıştırma hatası:", err);
    buildPaginatedTextDocSlides(file.name, presenter, [
      `Tablo Belgesi: ${file.name} (${Math.max(1, Math.round(file.size / 1024))} KB)`,
      "Bu tablo dosyası çalışma masasına alındı."
    ]);
  }
}

async function openTextDocumentPresentation(file, presenter) {
  const pptxWrapper = document.getElementById('docPptxWrapper');
  const titleText = document.getElementById('pptxTitleText');
  if (pptxWrapper) pptxWrapper.classList.remove('hidden');
  if (titleText) titleText.innerText = file.name;
  const raw = await file.text();
  const cleanRaw = raw.replace(/^\uFEFF/, '');
  const lines = cleanRaw.split(/\r?\n/).map(l => l.trim()).filter(Boolean);
  buildPaginatedTextDocSlides(file.name, presenter, lines);
}

function wrapLongDocLines(lines, maxLineChars = 180) {
  const out = [];
  (Array.isArray(lines) ? lines : []).forEach((line) => {
    const clean = String(line || '').trim();
    if (!clean) return;
    if (clean.length <= maxLineChars) {
      out.push(clean);
      return;
    }
    const words = clean.split(/\s+/);
    let buf = '';
    words.forEach((w) => {
      if ((buf + ' ' + w).trim().length > maxLineChars && buf) {
        out.push(buf);
        buf = w;
      } else {
        buf = buf ? (buf + ' ' + w) : w;
      }
    });
    if (buf) out.push(buf);
  });
  return out;
}

function buildPaginatedTextDocSlides(fileName, presenter, lines) {
  const wrappedLines = wrapLongDocLines(lines, 165);
  const safeLines = wrappedLines.length > 0 ? wrappedLines : ["(Belgede görüntülenecek metin bulunamadı)"];
  const linesPerPage = 7;
  const slides = [];
  for (let i = 0; i < safeLines.length; i += linesPerPage) {
    const pageNo = Math.floor(i / linesPerPage) + 1;
    slides.push({
      slideNumber: pageNo,
      title: `${fileName} • Sayfa ${pageNo}`,
      paragraphs: safeLines.slice(i, i + linesPerPage),
      images: []
    });
  }
  const pptxWrapper = document.getElementById('docPptxWrapper');
  const titleText = document.getElementById('pptxTitleText');
  if (pptxWrapper) pptxWrapper.classList.remove('hidden');
  if (titleText) titleText.innerText = fileName;

  pptxParsedSlides = slides;
  currentPptxSlideIndex = 0;
  docDrawHistory = [];
  if (isInstructor && !isAnotherPeerPresenting()) {
    const docId = createDocId();
    activeSyncedDocState = {
      docId,
      docType: 'pptx',
      fileName,
      presenterPeerId: myPeerId,
      presenterName: presenter || 'Eğitmen',
      lockedAt: Date.now(),
      slides,
      slideIndex: 0
    };
    saveDocStateCache(activeSyncedDocState);
    syncDocActionButtonsState(true);
    renderPptxSlide(0);
    publishRoomBroadcast({ action: 'DOC_META', docMeta: buildDocMetaFromState(activeSyncedDocState) }, 1);
    sendDocContentToTarget(null, docId, 0);
    publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() }, 1);
  } else {
    renderPptxSlide(0);
  }
  switchMainView('doc', true);
  resetDocView();
  setTimeout(() => { fitDocToViewport(); resizeAnnotationCanvas(); }, 200);
  showToast(`Belge sayfalara ayrıldı (${slides.length} Sayfa) ve sınıfa yansıtıldı.`);
}

async function ensurePdfPageReady(docId, slideIdx, targetPeerId = null) {
  if (!activePdfContext || activePdfContext.docId !== docId) return false;
  if (!activeSyncedDocState || activeSyncedDocState.docId !== docId || !isCurrentDocOwner()) return false;
  const idx = Number(slideIdx);
  if (Number.isNaN(idx) || idx < 0 || idx >= activePdfContext.totalPages) return false;

  const syncSlide = activeSyncedDocState.slides && activeSyncedDocState.slides[idx];
  if (syncSlide && !syncSlide._renderingLocalPdf) {
    return true;
  }

  const key = `${docId}_${idx}`;
  if (activePdfRenderPromises.has(key)) {
    await activePdfRenderPromises.get(key);
    return true;
  }

  const pTask = (async () => {
    try {
      const rendered = await activePdfContext.renderOnePdfPage(idx + 1);
      if (!activeSyncedDocState || activeSyncedDocState.docId !== docId) return false;
      pptxParsedSlides[idx] = {
        slideNumber: idx + 1,
        title: `${activePdfContext.fileName} • Sayfa ${idx + 1}`,
        paragraphs: [],
        images: [rendered.localUrl],
        _pendingSync: false,
        _renderingLocalPdf: false
      };
      activeSyncedDocState.slides[idx] = {
        slideNumber: idx + 1,
        title: `${activePdfContext.fileName} • Sayfa ${idx + 1}`,
        paragraphs: [],
        images: rendered.syncUrl ? [rendered.syncUrl] : [],
        _renderingLocalPdf: false
      };
      if (currentPptxSlideIndex === idx) {
        renderPptxSlide(idx);
      }
      sendSingleSlideToTarget(targetPeerId, docId, idx, 0);
      return true;
    } catch (e) {
      return false;
    } finally {
      activePdfRenderPromises.delete(key);
    }
  })();

  activePdfRenderPromises.set(key, pTask);
  return await pTask;
}

async function openPdfPresentation(file, fileUrl, presenter) {
  const pdfFrame = document.getElementById('docPdfFrame');
  if (window.pdfjsLib) {
    try {
      showToast("PDF 1. sayfa anında sınıfa yansıtılıyor...");
      const buf = await file.arrayBuffer();
      const docOpts = {
        data: buf,
        cMapUrl: 'https://cdnjs.cloudflare.com/ajax/libs/pdf.js/3.11.174/cmaps/',
        cMapPacked: true,
        standardFontDataUrl: 'https://cdnjs.cloudflare.com/ajax/libs/pdf.js/3.11.174/standard_fonts/'
      };
      let pdf = null;
      try {
        pdf = await window.pdfjsLib.getDocument(docOpts).promise;
      } catch (workerErr) {
        pdf = await window.pdfjsLib.getDocument({ ...docOpts, disableWorker: true, isEvalSupported: false }).promise;
      }
      const totalPages = Math.min(pdf.numPages, 40);
      if (totalPages > 0) {
        const docId = createDocId();
        const localSlides = Array.from({ length: totalPages }, (_, idx) => ({
          slideNumber: idx + 1,
          title: `${file.name} • Sayfa ${idx + 1}`,
          paragraphs: [],
          images: [],
          _pendingSync: idx > 0,
          _renderingLocalPdf: idx > 0
        }));
        const syncSlides = Array.from({ length: totalPages }, (_, idx) => ({
          slideNumber: idx + 1,
          title: `${file.name} • Sayfa ${idx + 1}`,
          paragraphs: [],
          images: [],
          _renderingLocalPdf: true
        }));

        const renderOnePdfPage = async (pageNo) => {
          const page = await pdf.getPage(pageNo);
          const vp = page.getViewport({ scale: 1.0 });
          const targetW = Math.min(1280, Math.max(840, vp.width * 1.45));
          const scaledVp = page.getViewport({ scale: targetW / vp.width });
          const c = document.createElement('canvas');
          c.width = Math.max(1, Math.round(scaledVp.width));
          c.height = Math.max(1, Math.round(scaledVp.height));
          const rCtx = c.getContext('2d');
          // Şeffaf arka planlı PDF'lerde JPEG siyaha dönüp siyah yazıyı yutmasın diye beyaz zemin boya
          rCtx.fillStyle = '#ffffff';
          rCtx.fillRect(0, 0, c.width, c.height);
          await page.render({ canvasContext: rCtx, viewport: scaledVp, background: 'rgb(255,255,255)' }).promise;
          const localUrl = c.toDataURL('image/jpeg', 0.86);
          const syncUrl = compressCanvasToBudget(c, 32000);
          return { localUrl, syncUrl };
        };

        activePdfContext = { docId, pdf, fileName: file.name, totalPages, renderOnePdfPage };

        // 1. Sayfayı hemen üret ve anında tüm sınıfa gönder
        const firstRendered = await renderOnePdfPage(1);
        localSlides[0] = {
          slideNumber: 1,
          title: `${file.name} • Sayfa 1`,
          paragraphs: [],
          images: [firstRendered.localUrl],
          _pendingSync: false,
          _renderingLocalPdf: false
        };
        syncSlides[0] = {
          slideNumber: 1,
          title: `${file.name} • Sayfa 1`,
          paragraphs: [],
          images: firstRendered.syncUrl ? [firstRendered.syncUrl] : [],
          _renderingLocalPdf: false
        };

        const pptxWrapper = document.getElementById('docPptxWrapper');
        const titleText = document.getElementById('pptxTitleText');
        if (pptxWrapper) pptxWrapper.classList.remove('hidden');
        if (titleText) titleText.innerText = file.name;
        pptxParsedSlides = localSlides;
        currentPptxSlideIndex = 0;
        docDrawHistory = [];

        activeSyncedDocState = {
          docId,
          docType: 'pptx',
          fileName: file.name,
          presenterPeerId: myPeerId,
          presenterName: presenter || currentUserName || 'Eğitmen',
          lockedAt: Date.now(),
          slides: syncSlides,
          slideIndex: 0
        };
        saveDocStateCache(activeSyncedDocState);
        syncDocActionButtonsState(true);
        renderPptxSlide(0);
        switchMainView('doc', true);
        resetDocView();
        setTimeout(() => { fitDocToViewport(); resizeAnnotationCanvas(); }, 160);

        publishRoomBroadcast({ action: 'DOC_META', docMeta: buildDocMetaFromState(activeSyncedDocState) }, 1);
        sendSingleSlideToTarget(null, docId, 0, 0);
        publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() }, 1);

        // Kalan sayfaları arka planda arayüzü dondurmadan sırayla hazırla
        (async () => {
          for (let idx = 1; idx < totalPages; idx++) {
            if (!activeSyncedDocState || activeSyncedDocState.docId !== docId || !isCurrentDocOwner()) return;
            await ensurePdfPageReady(docId, idx);
            await new Promise(r => setTimeout(r, 15));
          }
        })();
        return;
      }
    } catch (err) {
      console.warn("PDF sayfa dönüştürme hatası, iframe yedeğine geçiliyor:", err);
    }
  }

  if (pdfFrame) {
    pdfFrame.src = fileUrl;
    pdfFrame.classList.remove('hidden');
  }
  const docId = createDocId();
  docDrawHistory = [];
  activeSyncedDocState = {
    docId,
    docType: 'generic',
    fileName: file.name + ' (PDF Sunumu)',
    presenterPeerId: myPeerId,
    presenterName: presenter || currentUserName || 'Eğitmen',
    lockedAt: Date.now()
  };
  saveDocStateCache(activeSyncedDocState);
  syncDocActionButtonsState(true);
  publishRoomBroadcast({ action: 'DOC_META', docMeta: buildDocMetaFromState(activeSyncedDocState) }, 1);
  publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() }, 1);
  switchMainView('doc', true);
  resetDocView();
  showToast("PDF belgesi açıldı.");
}

// 13.1 POWERPOINT (.PPTX / .PPT) SUNUM AYRIŞTIRICI VE OYNATICI
function setPptxSlideHeadingText(text) {
  const span = document.getElementById('pptxSlideTitleText');
  if (span) {
    span.textContent = text;
  } else {
    const h3 = document.getElementById('pptxSlideTitle');
    if (h3) h3.textContent = text;
  }
}

async function openPowerPointPresentation(file) {
  const pptxWrapper = document.getElementById('docPptxWrapper');
  const titleText = document.getElementById('pptxTitleText');
  const slideBody = document.getElementById('pptxSlideBody');
  const slideImages = document.getElementById('pptxSlideImages');
  const counter = document.getElementById('pptxSlideCounter');
  const footerPage = document.getElementById('pptxFooterPage');

  if (pptxWrapper) pptxWrapper.classList.remove('hidden');
  if (titleText) titleText.innerText = file.name;
  setPptxSlideHeadingText("PowerPoint Yükleniyor...");
  if (slideBody) {
    slideBody.innerHTML = `
      <div class="flex flex-col items-center justify-center py-16 text-slate-400 gap-3">
        <div class="w-10 h-10 border-4 border-orange-500 border-t-transparent rounded-full animate-spin"></div>
        <p class="font-bold text-sm text-slate-300">PowerPoint slaytları taranıyor ve hazırlanıyor...</p>
      </div>
    `;
  }
  if (slideImages) {
    slideImages.classList.add('hidden');
    slideImages.innerHTML = "";
  }

  try {
    if (!window.JSZip) {
      throw new Error("JSZip kütüphanesi henüz yüklenmedi.");
    }

    const zip = await JSZip.loadAsync(file);
    
    // 1. ppt/media içerisindeki görselleri çıkar ve küçük/büyük harf duyarsız eşle
    const mediaMap = {};
    const mediaMapLower = {};
    const mediaFiles = Object.keys(zip.files).filter(path => path.match(/^ppt\/media\//i) && !zip.files[path].dir);
    for (const mPath of mediaFiles) {
      try {
        const blob = await zip.files[mPath].async('blob');
        const blobUrl = URL.createObjectURL(blob);
        currentPptxBlobUrls.push(blobUrl);
        mediaMap[mPath] = blobUrl;
        mediaMapLower[mPath.toLowerCase()] = blobUrl;
      } catch(e) {}
    }

    // 2. ppt/slides/slide*.xml dosyalarını bul ve sırala
    const slideFileNames = Object.keys(zip.files)
      .filter(path => path.match(/^ppt\/slides\/slide\d+\.xml$/i))
      .sort((a, b) => {
        const numA = parseInt(a.match(/slide(\d+)\.xml/i)[1]) || 0;
        const numB = parseInt(b.match(/slide(\d+)\.xml/i)[1]) || 0;
        return numA - numB;
      });

    if (slideFileNames.length === 0) {
      throw new Error("Sunum içinde slayt bulunamadı veya dosya formatı desteklenmiyor.");
    }

    const parsedSlides = [];

    for (let i = 0; i < slideFileNames.length; i++) {
      const sPath = slideFileNames[i];
      const xmlText = await zip.files[sPath].async('string');

      // İlişkili görselleri bul
      const relPath = sPath.replace('ppt/slides/', 'ppt/slides/_rels/') + '.rels';
      const slideImagesList = [];
      if (zip.files[relPath]) {
        try {
          const relText = await zip.files[relPath].async('string');
          const relMatches = relText.match(/<Relationship[^>]+>/gi) || [];
          for (const r of relMatches) {
            if (/TargetMode=["']External["']/i.test(r)) continue;
            const targetMatch = r.match(/Target=["']([^"']+)["']/i);
            if (targetMatch) {
              let target = targetMatch[1].replace(/\\/g, '/').replace(/^(\.\/)+/, '').replace(/^\/+/, '');
              if (target.startsWith('../')) target = 'ppt/' + target.replace(/^(\.\.\/)+/, '');
              else if (!target.startsWith('ppt/')) target = 'ppt/slides/' + target;
              const imgMatched = mediaMap[target] || mediaMapLower[target.toLowerCase()];
              if (imgMatched && !slideImagesList.includes(imgMatched)) {
                slideImagesList.push(imgMatched);
              }
            }
          }
        } catch(e) {}
      }

      // Başlık ve metin paragraflarını DOMParser ile tam ayrıştır (mc:Fallback tekrarlarını hariç tut)
      let slideTitleStr = "";
      const paragraphs = [];
      try {
        const xmlDoc = new DOMParser().parseFromString(xmlText, 'text/xml');
        const getNodesByLocalName = (root, local) => {
          const out = [];
          const walk = (node) => {
            if (!node) return;
            if (node.localName === 'Fallback') return;
            if (node.localName === local) out.push(node);
            const children = node.childNodes;
            for (let k = 0; k < children.length; k++) walk(children[k]);
          };
          walk(root);
          return out;
        };
        const spNodes = getNodesByLocalName(xmlDoc.documentElement, 'sp');
        const tblNodes = getNodesByLocalName(xmlDoc.documentElement, 'tbl');

        const extractParagraphsFromNode = (container) => {
          const pNodes = getNodesByLocalName(container, 'p');
          const lines = [];
          pNodes.forEach(pNode => {
            const tNodes = getNodesByLocalName(pNode, 't');
            const txt = tNodes.map(t => t.textContent || '').join('').trim();
            if (txt) lines.push(txt);
          });
          return lines;
        };

        spNodes.forEach(spNode => {
          const phNodes = getNodesByLocalName(spNode, 'ph');
          const isTitleShape = phNodes.some(ph => {
            const tp = (ph.getAttribute('type') || '').toLowerCase();
            return tp === 'title' || tp === 'ctrtitle' || tp === 'subtitle';
          });
          const lines = extractParagraphsFromNode(spNode);
          if (lines.length > 0) {
            if (isTitleShape && !slideTitleStr) {
              slideTitleStr = lines[0];
              if (lines.length > 1) paragraphs.push(...lines.slice(1));
            } else {
              paragraphs.push(...lines);
            }
          }
        });

        tblNodes.forEach(tblNode => {
          const trNodes = getNodesByLocalName(tblNode, 'tr');
          trNodes.forEach(tr => {
            const tcNodes = getNodesByLocalName(tr, 'tc');
            const rowParts = [];
            tcNodes.forEach(tc => {
              const cellLines = extractParagraphsFromNode(tc);
              if (cellLines.length > 0) rowParts.push(cellLines.join(' '));
            });
            const rowText = rowParts.join(' • ').trim();
            if (rowText) paragraphs.push(rowText);
          });
        });
      } catch (xmlErr) {
        const shapes = xmlText.split('</p:sp>');
        for (const sp of shapes) {
          const isTitleShape = sp.includes('type="title"') || sp.includes('type="ctrTitle"');
          const pMatches = sp.match(/<a:p[ >][\s\S]*?<\/a:p>/gi) || [];
          const shapeTexts = [];
          for (const p of pMatches) {
            const tMatches = p.match(/<a:t[^>]*>[\s\S]*?<\/a:t>/gi) || [];
            const text = tMatches.map(t => t.replace(/<[^>]+>/g, '')).join('').trim();
            if (text) shapeTexts.push(text);
          }
          if (shapeTexts.length > 0) {
            if (isTitleShape && !slideTitleStr) slideTitleStr = shapeTexts.join(' ');
            else paragraphs.push(...shapeTexts);
          }
        }
      }

      if (!slideTitleStr && paragraphs.length > 0) {
        slideTitleStr = paragraphs.shift();
      }

      parsedSlides.push({
        slideNumber: i + 1,
        title: slideTitleStr || `Slayt ${i + 1}`,
        paragraphs: paragraphs,
        images: slideImagesList
      });
    }

    pptxParsedSlides = parsedSlides;
    currentPptxSlideIndex = 0;
    docDrawHistory = [];

    if (isInstructor && !isAnotherPeerPresenting()) {
      const syncSlides = [];
      for (const sl of parsedSlides) {
        const imgs = [];
        if (sl.images && sl.images.length > 0) {
          const rawImgs = sl.images.slice(0, 3);
          const perBudget = rawImgs.length > 1 ? 18000 : 32000;
          for (const imgSrc of rawImgs) {
            const comp = await compressImageDataToBudget(imgSrc, 860, perBudget);
            if (comp) imgs.push(comp);
          }
        }
        syncSlides.push({
          slideNumber: sl.slideNumber,
          title: sl.title,
          paragraphs: sl.paragraphs,
          images: imgs
        });
      }
      const docId = createDocId();
      activeSyncedDocState = {
        docId,
        docType: 'pptx',
        fileName: file.name,
        presenterPeerId: myPeerId,
        presenterName: currentUserName || "Eğitmen",
        lockedAt: Date.now(),
        slides: syncSlides,
        slideIndex: 0
      };
      saveDocStateCache(activeSyncedDocState);
      syncDocActionButtonsState(true);
      renderPptxSlide(0);
      publishRoomBroadcast({ action: 'DOC_META', docMeta: buildDocMetaFromState(activeSyncedDocState) }, 1);
      sendDocContentToTarget(null, docId, 0);
      publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() }, 1);
    } else {
      renderPptxSlide(0);
    }
    showToast(`PowerPoint sunumu başarıyla açıldı (${parsedSlides.length} Slayt) ve sınıfa yansıtıldı!`);

  } catch (err) {
    console.warn("PPTX açma yedeğine geçiliyor:", err);
    buildPaginatedTextDocSlides(file.name, currentUserName || "Eğitmen", [
      `Sunum Dosyası: ${file.name} (${Math.max(1, Math.round(file.size / 1024))} KB)`,
      "Bu PowerPoint dosyası eski ikili biçimde (.ppt) veya korumalı yapıda olabilir.",
      "Daha yüksek görüntü kalitesi için sunumu PDF olarak dışa aktarıp yükleyebilirsiniz."
    ]);
    return;
  }

  switchMainView('doc', true);
  resetDocView();
  setTimeout(resizeAnnotationCanvas, 300);
}

function renderPptxSlide(index) {
  if (!pptxParsedSlides || pptxParsedSlides.length === 0) return;
  if (index < 0) index = 0;
  if (index >= pptxParsedSlides.length) index = pptxParsedSlides.length - 1;
  currentPptxSlideIndex = index;

  const slide = pptxParsedSlides[index];
  const slideBody = document.getElementById('pptxSlideBody');
  const slideImages = document.getElementById('pptxSlideImages');
  const counter = document.getElementById('pptxSlideCounter');
  const footerPage = document.getElementById('pptxFooterPage');
  const prevBtn = document.getElementById('pptxPrevBtn');
  const nextBtn = document.getElementById('pptxNextBtn');
  const slideCard = document.getElementById('pptxSlideCard');
  const headingRow = document.getElementById('pptxSlideHeadingRow');
  const footerBar = document.getElementById('pptxSlideFooterBar');

  setPptxSlideHeadingText(slide.title);
  if (counter) counter.innerText = `${index + 1} / ${pptxParsedSlides.length}`;
  if (footerPage) footerPage.innerText = `Slayt ${index + 1}`;

  // Yalnızca sunumu açan kişi (isCurrentDocOwner) sayfa değiştirebilir; diğer eğitmenler ve katılımcılarda tuşlar gizlenir
  const canNavigateSlides = isCurrentDocOwner();
  const atStart = index <= 0;
  const atEnd = index >= pptxParsedSlides.length - 1;
  if (prevBtn) {
    prevBtn.classList.toggle('hidden', !canNavigateSlides);
    prevBtn.disabled = !canNavigateSlides || atStart;
  }
  if (nextBtn) {
    nextBtn.classList.toggle('hidden', !canNavigateSlides);
    nextBtn.disabled = !canNavigateSlides || atEnd;
  }

  const tbPrev = document.getElementById('docToolbarPrevBtn');
  const tbNext = document.getElementById('docToolbarNextBtn');
  const floatNav = document.getElementById('docFloatingPageNav');
  const floatPrev = document.getElementById('docFloatPrevBtn');
  const floatNext = document.getElementById('docFloatNextBtn');
  const floatCounter = document.getElementById('docFloatPageCounter');

  if (tbPrev) {
    tbPrev.classList.toggle('hidden', !canNavigateSlides);
    tbPrev.classList.toggle('flex', Boolean(canNavigateSlides));
    tbPrev.disabled = !canNavigateSlides || atStart;
  }
  if (tbNext) {
    tbNext.classList.toggle('hidden', !canNavigateSlides);
    tbNext.classList.toggle('flex', Boolean(canNavigateSlides));
    tbNext.disabled = !canNavigateSlides || atEnd;
  }
  if (floatNav) {
    floatNav.classList.toggle('hidden', !canNavigateSlides);
  }
  if (floatPrev) floatPrev.disabled = !canNavigateSlides || atStart;
  if (floatNext) floatNext.disabled = !canNavigateSlides || atEnd;
  if (floatCounter) floatCounter.innerText = `${index + 1} / ${pptxParsedSlides.length}`;

  const paras = Array.isArray(slide.paragraphs) ? slide.paragraphs : [];
  const imgs = Array.isArray(slide.images) ? slide.images : [];
  const imageOnlySlide = !slide._pendingSync && paras.length === 0 && imgs.length > 0;

  if (headingRow) headingRow.classList.toggle('hidden', imageOnlySlide);
  if (footerBar) footerBar.classList.toggle('hidden', imageOnlySlide);
  if (slideCard) {
    slideCard.className = imageOnlySlide
      ? "relative w-full flex-1 min-h-0 bg-[#02152B] border border-[#75A7CA]/25 rounded-xl p-1 sm:p-1.5 flex flex-col justify-center overflow-hidden shadow-2xl"
      : "relative w-full flex-1 min-h-0 bg-gradient-to-br from-slate-950 via-slate-900 to-slate-950 border border-slate-800 rounded-xl p-2.5 sm:p-4 flex flex-col justify-between overflow-hidden shadow-2xl";
  }

  if (slideBody) {
    if (slide._pendingSync) {
      slideBody.classList.remove('hidden');
      slideBody.innerHTML = `
        <div class="flex flex-col items-center justify-center py-12 text-sky-200 gap-3">
          <div class="w-9 h-9 border-4 border-[#0074C8] border-t-transparent rounded-full animate-spin"></div>
          <p class="font-bold text-xs sm:text-sm">Slayt eğitmenden aktarılıyor, lütfen bekleyin...</p>
        </div>
      `;
      if (!isCurrentDocOwner() && activeSyncedDocState && activeSyncedDocState.docId) {
        requestDocSlidesFromRoom(activeSyncedDocState.docId, index);
      }
    } else if (imageOnlySlide) {
      slideBody.classList.add('hidden');
      slideBody.innerHTML = "";
    } else if (paras.length === 0 && imgs.length === 0) {
      slideBody.classList.remove('hidden');
      slideBody.innerHTML = `
        <div class="text-center py-10 text-slate-300 italic text-xs sm:text-sm">
          <p>Bu slaytta görüntülenecek ek içerik bulunmuyor.</p>
        </div>
      `;
    } else {
      slideBody.classList.remove('hidden');
      slideBody.innerHTML = paras.map(p => `
        <div class="flex items-start gap-3 bg-slate-900/60 p-3 rounded-xl border border-slate-800 shadow-sm">
          <span class="w-2.5 h-2.5 rounded-full bg-[#0074C8] mt-2 shrink-0 shadow"></span>
          <span class="text-slate-100 font-semibold text-sm sm:text-lg leading-snug">${escapeHtml(p)}</span>
        </div>
      `).join('');
    }
  }

  if (slideImages) {
    if (slide.images && slide.images.length > 0) {
      slideImages.classList.remove('hidden');
      slideImages.className = imageOnlySlide
        ? "flex-1 w-full h-full min-h-0 flex items-center justify-center overflow-hidden"
        : "flex flex-wrap gap-2 mt-1.5 pt-1.5 border-t border-slate-800/60 justify-center items-center";
      slideImages.innerHTML = slide.images.map(imgUrl => `
        <img src="${imgUrl}" onload="fitDocToViewport()" class="${imageOnlySlide ? 'w-full h-full object-contain' : 'w-auto h-auto max-w-full max-h-full rounded-xl border border-[#75A7CA]/30 shadow-lg object-contain bg-black/30'}" alt="Slayt Görseli">
      `).join('');
    } else {
      slideImages.classList.add('hidden');
      slideImages.innerHTML = "";
    }
  }

  setTimeout(() => {
    fitDocToViewport();
    resizeAnnotationCanvas();
  }, 100);
}

function prevPptxSlide() {
  if (!isCurrentDocOwner()) {
    showToast("Sunumu yalnızca sunumu açan kişi değiştirebilir.");
    return;
  }
  if (currentPptxSlideIndex > 0) {
    const nextIdx = currentPptxSlideIndex - 1;
    renderPptxSlide(nextIdx);
    if (activeSyncedDocState && activeSyncedDocState.docType === 'pptx') {
      activeSyncedDocState.slideIndex = nextIdx;
      saveDocStateCache(activeSyncedDocState);
      publishRoomBroadcast({
        action: 'DOC_SLIDE',
        docId: activeSyncedDocState.docId,
        presenterPeerId: myPeerId,
        slideIndex: nextIdx
      }, 1);
      if (activePdfContext && activePdfContext.docId === activeSyncedDocState.docId) {
        ensurePdfPageReady(activeSyncedDocState.docId, nextIdx);
      } else {
        sendDocContentToTarget(null, activeSyncedDocState.docId, nextIdx);
      }
      publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() }, 1);
    }
  }
}

function nextPptxSlide() {
  if (!isCurrentDocOwner()) {
    showToast("Sunumu yalnızca sunumu açan kişi değiştirebilir.");
    return;
  }
  if (currentPptxSlideIndex + 1 < pptxParsedSlides.length) {
    const nextIdx = currentPptxSlideIndex + 1;
    renderPptxSlide(nextIdx);
    if (activeSyncedDocState && activeSyncedDocState.docType === 'pptx') {
      activeSyncedDocState.slideIndex = nextIdx;
      saveDocStateCache(activeSyncedDocState);
      publishRoomBroadcast({
        action: 'DOC_SLIDE',
        docId: activeSyncedDocState.docId,
        presenterPeerId: myPeerId,
        slideIndex: nextIdx
      }, 1);
      if (activePdfContext && activePdfContext.docId === activeSyncedDocState.docId) {
        ensurePdfPageReady(activeSyncedDocState.docId, nextIdx);
      } else {
        sendDocContentToTarget(null, activeSyncedDocState.docId, nextIdx);
      }
      publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() }, 1);
    }
  }
}

function resetDocStageContentUI() {
  clearDocSlideStreamTimers();
  clearDocStateCache();
  revokeCurrentDocUrls();
  activePdfContext = null;
  activePdfRenderPromises.clear();
  activeSyncedDocState = null;
  docDrawHistory = [];
  incomingImageChunks.clear();
  incomingSlideChunks.clear();
  pptxParsedSlides = [];
  currentPptxSlideIndex = 0;

  const fileNameEl = document.getElementById('currentFileName');
  if (fileNameEl) fileNameEl.innerText = "Dosya seçilmedi";
  const emptyPrompt = document.getElementById('emptyUploadPrompt');
  if (emptyPrompt) emptyPrompt.classList.remove('hidden');
  const transformLayer = document.getElementById('docTransformLayer');
  if (transformLayer) transformLayer.classList.add('hidden');

  const pdfFrame = document.getElementById('docPdfFrame');
  const videoEl = document.getElementById('docVideo');
  const imgEl = document.getElementById('docImage');
  const genericCard = document.getElementById('docGenericCard');
  const pptxWrapper = document.getElementById('docPptxWrapper');

  if (videoEl) {
    try { videoEl.pause(); videoEl.removeAttribute('src'); videoEl.load(); } catch (e) {}
    videoEl.classList.add('hidden');
  }
  if (pdfFrame) {
    pdfFrame.removeAttribute('src');
    pdfFrame.classList.add('hidden');
  }
  if (imgEl) {
    imgEl.removeAttribute('src');
    imgEl.classList.add('hidden');
  }
  if (genericCard) genericCard.classList.add('hidden');
  if (pptxWrapper) pptxWrapper.classList.add('hidden');

  if (canvas && ctx) ctx.clearRect(0, 0, canvas.width, canvas.height);
  syncDocActionButtonsState(false);
  syncPresentationFocusMode();
}

function removeLoadedPresentation(skipBroadcast = false) {
  if (!skipBroadcast && !isCurrentDocOwner()) {
    showToast("Sunumu yalnızca sunumu açan kişi kaldırabilir.");
    return;
  }
  const removedDocId = activeSyncedDocState && activeSyncedDocState.docId;
  const wasOwner = isCurrentDocOwner();
  resetDocStageContentUI();
  if (!skipBroadcast && wasOwner) {
    publishRoomBroadcast({ action: 'DOC_REMOVE', docId: removedDocId, presenterPeerId: myPeerId }, 1);
    publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() }, 1);
    showToast("Yüklü sunum / dosya kaldırıldı. Yenisini yükleyebilirsiniz.");
  }
}

function closePresentationArea(skipBroadcast = false) {
  if (!skipBroadcast && isAnotherPeerPresenting()) {
    showToast(`Sunumu yalnızca sunumu açan kişi (${activeSyncedDocState.presenterName || 'Eğitmen'}) kapatabilir.`);
    return;
  }
  const closedDocId = activeSyncedDocState && activeSyncedDocState.docId;
  const wasOwner = isCurrentDocOwner();
  resetDocStageContentUI();
  switchMainView('video', true);
  if (!skipBroadcast && wasOwner) {
    publishRoomBroadcast({ action: 'DOC_CLOSE', docId: closedDocId, presenterPeerId: myPeerId }, 1);
    publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() }, 1);
    showToast("Sunum alanı kapatıldı, kamera ekranına dönüldü.");
  }
}

function replayDocDrawHistory(history) {
  if (!Array.isArray(history) || history.length === 0) return;
  setTimeout(() => {
    resizeAnnotationCanvas();
    history.forEach(seg => {
      if (Array.isArray(seg) && seg.length >= 6) {
        drawSegmentOnCanvas(seg[0], seg[1], seg[2], seg[3], seg[4], seg[5]);
      }
    });
  }, 220);
}

function shouldAcceptIncomingDocLock(incomingMeta) {
  if (!incomingMeta || !incomingMeta.docId) return false;
  if (!activeSyncedDocState) return true;
  if (activeSyncedDocState.docId === incomingMeta.docId) return true;
  const curOwner = activeSyncedDocState.presenterPeerId;
  const newOwner = incomingMeta.presenterPeerId;
  if (curOwner && newOwner && curOwner === newOwner) return true;
  // Mevcut sunum sahibi odadan ayrılmışsa yeni sunumu kabul et
  if (curOwner && curOwner !== myPeerId && !roomPeers.has(curOwner)) return true;
  // Aynı anda iki kişi açmaya çalıştıysa milisaniye kilidine göre tek kazanan belirle
  const curTs = Number(activeSyncedDocState.lockedAt) || Number.MAX_SAFE_INTEGER;
  const incTs = Number(incomingMeta.lockedAt) || Number.MAX_SAFE_INTEGER;
  if (incTs < curTs) return true;
  if (incTs === curTs && String(newOwner || '') < String(curOwner || '')) return true;
  return false;
}

function applyRemoteDocMeta(docMeta) {
  if (!docMeta || !docMeta.docId) return;
  if (!shouldAcceptIncomingDocLock(docMeta)) {
    if (isCurrentDocOwner() && activeSyncedDocState) {
      // Bizim sunum kilidimiz daha önce alınmış; karşı tarafa kilidimizi hatırlat
      publishRoomBroadcast({ action: 'DOC_META', docMeta: buildDocMetaFromState(activeSyncedDocState) }, 1);
      sendDocContentToTarget(docMeta.presenterPeerId || null, activeSyncedDocState.docId, activeSyncedDocState.slideIndex || 0);
    }
    return;
  }

  const sameDoc = activeSyncedDocState && activeSyncedDocState.docId === docMeta.docId;

  if (sameDoc) {
    if (docMeta.presenterPeerId) activeSyncedDocState.presenterPeerId = docMeta.presenterPeerId;
    if (docMeta.presenterName) activeSyncedDocState.presenterName = docMeta.presenterName;
    if (typeof docMeta.slideIndex === 'number' && docMeta.docType === 'pptx') {
      activeSyncedDocState.slideIndex = docMeta.slideIndex;
      if (pptxParsedSlides.length > 0 && currentPptxSlideIndex !== docMeta.slideIndex) {
        renderPptxSlide(docMeta.slideIndex);
      }
    }
    updateDocToolbarPermissions();
    if (docMeta.docType === 'pptx' && pptxParsedSlides[currentPptxSlideIndex] && pptxParsedSlides[currentPptxSlideIndex]._pendingSync) {
      requestDocSlidesFromRoom(docMeta.docId, currentPptxSlideIndex);
    }
    return;
  }

  const outlines = Array.isArray(docMeta.slideOutlines) ? docMeta.slideOutlines : null;
  const total = Math.max(0, Number(docMeta.totalSlides) || (outlines ? outlines.length : 0));
  const placeholderSlides = docMeta.docType === 'pptx'
    ? Array.from({ length: total || 1 }, (_, idx) => {
        const out = outlines && outlines[idx];
        const hasImgs = out ? Boolean(out.hasImages) : true;
        return {
          slideNumber: (out && out.slideNumber) || (idx + 1),
          title: (out && out.title) || `${docMeta.fileName || 'Sunum'} • Slayt ${idx + 1}`,
          paragraphs: (out && Array.isArray(out.paragraphs)) ? out.paragraphs : [],
          images: [],
          _pendingSync: hasImgs
        };
      })
    : [];

  const initialDocState = {
    docId: docMeta.docId,
    docType: docMeta.docType,
    fileName: docMeta.fileName,
    presenterPeerId: docMeta.presenterPeerId || null,
    presenterName: docMeta.presenterName || 'Eğitmen',
    lockedAt: Number(docMeta.lockedAt) || Date.now(),
    slides: placeholderSlides,
    slideIndex: docMeta.slideIndex || 0,
    imageDataUrl: null
  };

  applyRemoteDocState(initialDocState);
  if (Array.isArray(docMeta.drawHistory) && docMeta.drawHistory.length > 0) {
    docDrawHistory = docMeta.drawHistory.slice();
    replayDocDrawHistory(docDrawHistory);
  }

  if (docMeta.docType === 'pptx' && docMeta.firstSlide && docMeta.firstSlide.slide) {
    applyIncomingSlideData({
      docId: docMeta.docId,
      slideIndex: docMeta.firstSlide.index,
      totalSlides: docMeta.totalSlides,
      slide: docMeta.firstSlide.slide
    });
  }
  const activeIdx = Number(docMeta.slideIndex) || 0;
  // Erken gelen slayt/görsel parçacıkları DOC_META'dan önce ulaştıysa anında birleştir
  const bufferedSlideDatas = earlySlideDataBuffer.get(docMeta.docId);
  if (bufferedSlideDatas && bufferedSlideDatas.length > 0) {
    earlySlideDataBuffer.delete(docMeta.docId);
    bufferedSlideDatas.forEach(p => applyIncomingSlideData(p));
  }
  const bufferedSlideChunks = earlySlideChunkBuffer.get(docMeta.docId);
  if (bufferedSlideChunks && bufferedSlideChunks.length > 0) {
    earlySlideChunkBuffer.delete(docMeta.docId);
    bufferedSlideChunks.forEach(p => applyIncomingSlideChunk(p));
  }
  const bufferedImageChunks = earlyImageChunkBuffer.get(docMeta.docId);
  if (bufferedImageChunks && bufferedImageChunks.length > 0) {
    earlyImageChunkBuffer.delete(docMeta.docId);
    bufferedImageChunks.forEach(p => applyIncomingImageChunk(p));
  }

  if ((docMeta.docType === 'pptx' && pptxParsedSlides[activeIdx] && pptxParsedSlides[activeIdx]._pendingSync) ||
      (docMeta.docType === 'image' && !(activeSyncedDocState && activeSyncedDocState.imageDataUrl))) {
    requestDocSlidesFromRoom(docMeta.docId, activeIdx);
  }
}

function pushToEarlyBuffer(map, docId, payload) {
  if (!docId || !payload) return;
  if (map.size > 6 && !map.has(docId)) {
    const firstKey = map.keys().next().value;
    map.delete(firstKey);
  }
  const arr = map.get(docId) || [];
  if (arr.length < 180) {
    arr.push(payload);
    map.set(docId, arr);
  }
}

function applyIncomingSlideChunk(payload) {
  if (!payload || !payload.docId || typeof payload.slideIndex !== 'number' || typeof payload.chunkIndex !== 'number') return;
  if (!activeSyncedDocState || activeSyncedDocState.docId !== payload.docId) {
    pushToEarlyBuffer(earlySlideChunkBuffer, payload.docId, payload);
    return;
  }

  const key = `${payload.docId}_${payload.slideIndex}`;
  let entry = incomingSlideChunks.get(key);
  if (!entry || entry.totalChunks !== payload.totalChunks) {
    entry = { totalChunks: payload.totalChunks, parts: new Array(payload.totalChunks).fill(null) };
    incomingSlideChunks.set(key, entry);
  }
  entry.parts[payload.chunkIndex] = payload.data || '';
  if (entry.parts.every(p => typeof p === 'string')) {
    const rawJson = entry.parts.join('');
    incomingSlideChunks.delete(key);
    try {
      const slideObj = JSON.parse(rawJson);
      applyIncomingSlideData({
        docId: payload.docId,
        slideIndex: payload.slideIndex,
        totalSlides: payload.totalSlides,
        slide: slideObj
      });
    } catch (e) {}
  }
}

function applyIncomingSlideData(payload) {
  if (!payload || !payload.docId || !payload.slide) return;
  if (!activeSyncedDocState || activeSyncedDocState.docId !== payload.docId) {
    pushToEarlyBuffer(earlySlideDataBuffer, payload.docId, payload);
    return;
  }

  const idx = Number(payload.slideIndex);
  if (Number.isNaN(idx) || idx < 0) return;

  if (!Array.isArray(activeSyncedDocState.slides)) activeSyncedDocState.slides = [];
  const cleanSlide = {
    slideNumber: payload.slide.slideNumber || (idx + 1),
    title: payload.slide.title || `Slayt ${idx + 1}`,
    paragraphs: Array.isArray(payload.slide.paragraphs) ? payload.slide.paragraphs : [],
    images: Array.isArray(payload.slide.images) ? payload.slide.images : [],
    _pendingSync: false
  };

  activeSyncedDocState.slides[idx] = cleanSlide;
  pptxParsedSlides[idx] = cleanSlide;

  if (idx === currentPptxSlideIndex) {
    renderPptxSlide(idx);
  }
}

function applyIncomingImageChunk(payload) {
  if (!payload || !payload.docId || typeof payload.chunkIndex !== 'number') return;
  if (!activeSyncedDocState || activeSyncedDocState.docId !== payload.docId) {
    pushToEarlyBuffer(earlyImageChunkBuffer, payload.docId, payload);
    return;
  }

  let entry = incomingImageChunks.get(payload.docId);
  if (!entry || entry.totalChunks !== payload.totalChunks) {
    entry = { totalChunks: payload.totalChunks, parts: new Array(payload.totalChunks).fill(null) };
    incomingImageChunks.set(payload.docId, entry);
  }
  entry.parts[payload.chunkIndex] = payload.data || '';
  if (entry.parts.every(p => typeof p === 'string')) {
    const fullUrl = entry.parts.join('');
    incomingImageChunks.delete(payload.docId);
    activeSyncedDocState.imageDataUrl = fullUrl;
    const imgEl = document.getElementById('docImage');
    if (imgEl) {
      imgEl.src = fullUrl;
      imgEl.classList.remove('hidden');
    }
    setTimeout(() => { fitDocToViewport(); resizeAnnotationCanvas(); }, 100);
  }
}

function applyRemoteDocState(docState) {
  if (!docState) return;
  activeSyncedDocState = docState;
  saveDocStateCache(docState);
  syncDocActionButtonsState(true);
  document.getElementById('currentFileName').innerText = docState.fileName || 'Sunum';
  const docPres = document.getElementById('docPresenterName');
  if (docPres) docPres.innerText = docState.presenterName || 'Eğitmen';

  document.getElementById('emptyUploadPrompt').classList.add('hidden');
  document.getElementById('docTransformLayer').classList.remove('hidden');

  const pdfFrame = document.getElementById('docPdfFrame');
  const videoEl = document.getElementById('docVideo');
  const imgEl = document.getElementById('docImage');
  const genericCard = document.getElementById('docGenericCard');
  const pptxWrapper = document.getElementById('docPptxWrapper');

  if (pdfFrame) pdfFrame.classList.add('hidden');
  if (videoEl) videoEl.classList.add('hidden');
  if (imgEl) imgEl.classList.add('hidden');
  if (genericCard) genericCard.classList.add('hidden');
  if (pptxWrapper) pptxWrapper.classList.add('hidden');

  if (docState.docType === 'pptx' && Array.isArray(docState.slides)) {
    pptxParsedSlides = docState.slides;
    const titleText = document.getElementById('pptxTitleText');
    if (titleText) titleText.innerText = docState.fileName || 'PowerPoint Sunumu';
    if (pptxWrapper) pptxWrapper.classList.remove('hidden');
    renderPptxSlide(docState.slideIndex || 0);
  } else if (docState.docType === 'image') {
    if (docState.imageDataUrl && imgEl) {
      imgEl.src = docState.imageDataUrl;
      imgEl.classList.remove('hidden');
    }
  } else {
    document.getElementById('genericDocName').innerText = docState.fileName || 'Belge';
    if (genericCard) genericCard.classList.remove('hidden');
  }

  switchMainView('doc', true);
  resetDocView();
  syncPresentationFocusMode();
  setTimeout(() => {
    fitDocToViewport();
    resizeAnnotationCanvas();
  }, 160);
}

// PowerPoint Slaytları İçin Klavye Sol/Sağ Ok Tuşları Dinleyicisi (Yalnızca Sunumu Açan Kişi)
window.addEventListener('keydown', (e) => {
  if (!isCurrentDocOwner()) return;
  const pptxWrapper = document.getElementById('docPptxWrapper');
  if (pptxWrapper && !pptxWrapper.classList.contains('hidden') && currentMainView === 'doc') {
    if (e.key === 'ArrowLeft') {
      prevPptxSlide();
    } else if (e.key === 'ArrowRight') {
      nextPptxSlide();
    }
  }
});

// Belge Taşıma (Pan) ve Büyütme (Zoom)
function setDocTool(tool) {
  if (tool !== 'pan' && !isCurrentDocOwner()) {
    tool = 'pan';
    showToast("Sunum üzerinde yalnızca sunumu açan kişi çizim yapabilir.");
  }
  docTool = tool;
  const panBtn = document.getElementById('toolPanBtn');
  const drawBtn = document.getElementById('toolDrawBtn');
  const highlightBtn = document.getElementById('toolHighlightBtn');
  const canvas = document.getElementById('annotationCanvas');

  if (panBtn) panBtn.className = "p-1.5 px-2.5 rounded-lg font-bold text-slate-300 hover:text-white";
  if (drawBtn) drawBtn.className = "p-1.5 px-2.5 rounded-lg font-bold text-slate-300 hover:text-white";
  if (highlightBtn) highlightBtn.className = "p-1.5 px-2.5 rounded-lg font-bold text-slate-300 hover:text-white";

  if (tool === 'pan') {
    if (panBtn) panBtn.className = "p-1.5 px-2.5 rounded-lg font-bold bg-indigo-600 text-white";
    if (canvas) canvas.style.pointerEvents = "none";
  } else {
    if (canvas) canvas.style.pointerEvents = "auto";
    if (tool === 'draw') {
      if (drawBtn) drawBtn.className = "p-1.5 px-2.5 rounded-lg font-bold bg-indigo-600 text-white";
    } else {
      if (highlightBtn) highlightBtn.className = "p-1.5 px-2.5 rounded-lg font-bold bg-amber-500 text-slate-950";
    }
  }
}

function clampDocPan() {
  if (docScale <= 1.01) {
    docScale = 1.0;
    docPosX = 0;
    docPosY = 0;
    return;
  }
  const vp = document.getElementById('docViewport');
  const vw = vp ? vp.clientWidth : window.innerWidth;
  const vh = vp ? vp.clientHeight : window.innerHeight;
  const maxPanX = Math.max(0, (vw * (docScale - 1)) / 2);
  const maxPanY = Math.max(0, (vh * (docScale - 1)) / 2);
  docPosX = Math.min(maxPanX, Math.max(-maxPanX, docPosX));
  docPosY = Math.min(maxPanY, Math.max(-maxPanY, docPosY));
}

function zoomDoc(delta) {
  docScale = Math.min(Math.max(1.0, docScale + delta), 4.0);
  applyDocTransform();
}

// Telefon, Tablet ve Bilgisayar İçin Akıllı Sunum / Belge Ekrana Sığdırma Motoru
function fitDocToViewport() {
  const vp = document.getElementById('docViewport');
  const content = document.getElementById('docContentWrapper');
  const pptxWrap = document.getElementById('docPptxWrapper');
  const pdfFrame = document.getElementById('docPdfFrame');
  const imgEl = document.getElementById('docImage');
  const videoEl = document.getElementById('docVideo');
  if (!vp || vp.clientWidth <= 0 || vp.clientHeight <= 0) return;

  const vpStyle = window.getComputedStyle(vp);
  const padX = (parseFloat(vpStyle.paddingLeft) || 0) + (parseFloat(vpStyle.paddingRight) || 0);
  const padY = (parseFloat(vpStyle.paddingTop) || 0) + (parseFloat(vpStyle.paddingBottom) || 0);
  const availW = Math.max(180, vp.clientWidth - padX - 4);
  const availH = Math.max(140, vp.clientHeight - padY - 4);

  if (content) {
    content.style.width = availW + 'px';
    content.style.height = availH + 'px';
    content.style.maxWidth = availW + 'px';
    content.style.maxHeight = availH + 'px';
  }

  if (imgEl && !imgEl.classList.contains('hidden')) {
    imgEl.style.maxWidth = availW + 'px';
    imgEl.style.maxHeight = availH + 'px';
    imgEl.style.width = '100%';
    imgEl.style.height = '100%';
  }

  if (videoEl && !videoEl.classList.contains('hidden')) {
    videoEl.style.maxWidth = availW + 'px';
    videoEl.style.maxHeight = availH + 'px';
    videoEl.style.width = '100%';
    videoEl.style.height = '100%';
  }

  if (pdfFrame && !pdfFrame.classList.contains('hidden')) {
    pdfFrame.style.width = availW + 'px';
    pdfFrame.style.height = availH + 'px';
  }

  if (pptxWrap && !pptxWrap.classList.contains('hidden')) {
    const targetW = availW;
    const targetH = availH;
    pptxWrap.style.width = targetW + 'px';
    pptxWrap.style.maxWidth = availW + 'px';
    pptxWrap.style.maxHeight = availH + 'px';
    pptxWrap.style.height = targetH + 'px';

    const imgsBox = document.getElementById('pptxSlideImages');
    if (imgsBox && !imgsBox.classList.contains('hidden')) {
      const headerBar = document.getElementById('pptxHeaderBar');
      const headingRow = document.getElementById('pptxSlideHeadingRow');
      const bodyEl = document.getElementById('pptxSlideBody');
      const footerBar = document.getElementById('pptxSlideFooterBar');
      const hRowVisible = headingRow && !headingRow.classList.contains('hidden');
      const bVisible = bodyEl && !bodyEl.classList.contains('hidden');
      const fVisible = footerBar && !footerBar.classList.contains('hidden');
      const usedH =
        (headerBar ? headerBar.offsetHeight + 4 : 36) +
        (hRowVisible ? headingRow.offsetHeight + 8 : 0) +
        (bVisible ? bodyEl.offsetHeight + 8 : 0) +
        (fVisible ? footerBar.offsetHeight + 8 : 0) +
        8;
      const imgAvailH = bVisible ? Math.max(96, targetH - usedH) : Math.max(150, targetH - usedH);
      const imgAvailW = Math.max(160, targetW - 8);
      imgsBox.querySelectorAll('img').forEach(im => {
        im.style.maxHeight = imgAvailH + 'px';
        im.style.maxWidth = imgAvailW + 'px';
        if (bVisible) {
          im.style.width = 'auto';
          im.style.height = 'auto';
        } else {
          im.style.width = '100%';
          im.style.height = '100%';
        }
      });
    }
  }

  resizeAnnotationCanvas();
}

function resetDocView() {
  docScale = 1.0;
  docPosX = 0;
  docPosY = 0;
  applyDocTransform();
  fitDocToViewport();
}

function applyDocTransform() {
  clampDocPan();
  const layer = document.getElementById('docTransformLayer');
  if (layer) {
    layer.style.transform = `translate(${docPosX.toFixed(1)}px, ${docPosY.toFixed(1)}px) scale(${docScale.toFixed(3)})`;
  }
  const zoomPill = document.getElementById('docZoomResetPill');
  const zoomBadge = document.getElementById('docZoomLevelBadge');
  if (zoomPill) {
    zoomPill.classList.toggle('hidden', docScale <= 1.02);
  }
  if (zoomBadge) {
    zoomBadge.innerText = `%${Math.round(docScale * 100)}`;
  }
}

function getEventPoint(e) {
  if (e.touches && e.touches.length > 0) {
    return { x: e.touches[0].clientX, y: e.touches[0].clientY };
  }
  if (e.changedTouches && e.changedTouches.length > 0) {
    return { x: e.changedTouches[0].clientX, y: e.changedTouches[0].clientY };
  }
  return { x: e.clientX, y: e.clientY };
}

// Yalnızca Kullanıcının Kendi Ekranında İki Parmak Yakınlaştırma (Pinch-to-Zoom) ve Yakınken Kaydırma
let isPinchingDoc = false;
let pinchStartDist = 0;
let pinchStartScale = 1.0;
let pinchStartPosX = 0;
let pinchStartPosY = 0;
let pinchStartMidX = 0;
let pinchStartMidY = 0;
let lastDocTapTime = 0;

function getTouchPairMetrics(touches) {
  const dx = touches[0].clientX - touches[1].clientX;
  const dy = touches[0].clientY - touches[1].clientY;
  return {
    dist: Math.hypot(dx, dy),
    midX: (touches[0].clientX + touches[1].clientX) / 2,
    midY: (touches[0].clientY + touches[1].clientY) / 2
  };
}

function initDocPinchZoomGestures() {
  const vp = document.getElementById('docViewport');
  const layer = document.getElementById('docTransformLayer');
  if (!vp || !layer || vp.dataset.pinchBound === '1') return;
  vp.dataset.pinchBound = '1';

  vp.addEventListener('touchstart', (e) => {
    if (layer.classList.contains('hidden')) return;
    if (e.touches.length === 2) {
      isPinchingDoc = true;
      isPanning = false;
      layer.classList.add('is-gesturing');
      const m = getTouchPairMetrics(e.touches);
      pinchStartDist = Math.max(10, m.dist);
      pinchStartScale = docScale;
      pinchStartPosX = docPosX;
      pinchStartPosY = docPosY;
      pinchStartMidX = m.midX;
      pinchStartMidY = m.midY;
      if (e.cancelable) e.preventDefault();
    } else if (e.touches.length === 1 && docTool === 'pan') {
      const now = Date.now();
      if (now - lastDocTapTime < 280) {
        lastDocTapTime = 0;
        if (docScale > 1.05) {
          resetDocView();
        } else {
          docScale = 2.0;
          applyDocTransform();
        }
        if (e.cancelable) e.preventDefault();
        return;
      }
      lastDocTapTime = now;
      if (docScale > 1.02) {
        isPanning = true;
        layer.classList.add('is-gesturing');
        panStartX = e.touches[0].clientX - docPosX;
        panStartY = e.touches[0].clientY - docPosY;
      }
    }
  }, { passive: false });

  vp.addEventListener('touchmove', (e) => {
    if (layer.classList.contains('hidden')) return;
    if (isPinchingDoc && e.touches.length === 2) {
      if (e.cancelable) e.preventDefault();
      const m = getTouchPairMetrics(e.touches);
      const nextScale = Math.min(4.0, Math.max(1.0, pinchStartScale * (m.dist / pinchStartDist)));
      const rect = vp.getBoundingClientRect();
      const vpCenterX = rect.left + rect.width / 2;
      const vpCenterY = rect.top + rect.height / 2;
      const offsetX = pinchStartMidX - vpCenterX;
      const offsetY = pinchStartMidY - vpCenterY;
      const ratio = nextScale / pinchStartScale;
      docScale = nextScale;
      docPosX = (m.midX - vpCenterX) - (offsetX - pinchStartPosX) * ratio;
      docPosY = (m.midY - vpCenterY) - (offsetY - pinchStartPosY) * ratio;
      applyDocTransform();
    } else if (isPanning && e.touches.length === 1 && docScale > 1.02 && docTool === 'pan') {
      if (e.cancelable) e.preventDefault();
      docPosX = e.touches[0].clientX - panStartX;
      docPosY = e.touches[0].clientY - panStartY;
      applyDocTransform();
    }
  }, { passive: false });

  const endTouchGesture = (e) => {
    if (e.touches && e.touches.length === 1 && isPinchingDoc) {
      isPinchingDoc = false;
      if (docScale > 1.02 && docTool === 'pan') {
        isPanning = true;
        panStartX = e.touches[0].clientX - docPosX;
        panStartY = e.touches[0].clientY - docPosY;
      }
      return;
    }
    isPinchingDoc = false;
    isPanning = false;
    layer.classList.remove('is-gesturing');
  };
  vp.addEventListener('touchend', endTouchGesture);
  vp.addEventListener('touchcancel', endTouchGesture);

  // Masaüstü fare ile sürükleme (yalnızca yakınlaştırılmışken kendi ekranında)
  vp.addEventListener('mousedown', (e) => {
    if (layer.classList.contains('hidden') || docTool !== 'pan' || docScale <= 1.02) return;
    if (e.target && e.target.closest('button')) return;
    isPanning = true;
    layer.classList.add('is-gesturing');
    panStartX = e.clientX - docPosX;
    panStartY = e.clientY - docPosY;
  });
  window.addEventListener('mousemove', (e) => {
    if (!isPanning || docTool !== 'pan' || docScale <= 1.02) return;
    docPosX = e.clientX - panStartX;
    docPosY = e.clientY - panStartY;
    applyDocTransform();
  });
  window.addEventListener('mouseup', () => {
    if (isPanning) {
      isPanning = false;
      layer.classList.remove('is-gesturing');
    }
  });

  // Trackpad / Fare tekerleği ile kendi ekranında yakınlaştır-uzaklaştır
  vp.addEventListener('wheel', (e) => {
    if (layer.classList.contains('hidden') || currentMainView !== 'doc') return;
    e.preventDefault();
    const step = e.deltaY < 0 ? 0.14 : -0.14;
    zoomDoc(step);
  }, { passive: false });
}

// Çizim & İşaretleme (Canvas - Fare ve Dokunmatik Ekran Uyumlu)
const canvas = document.getElementById('annotationCanvas');
const ctx = canvas.getContext('2d');
canvas.style.touchAction = 'none';

function resizeAnnotationCanvas() {
  const content = document.getElementById('docContentWrapper');
  if (content && content.offsetWidth > 0 && content.offsetHeight > 0) {
    if (canvas.width === content.offsetWidth && canvas.height === content.offsetHeight) {
      return;
    }
    // Mevcut çizimleri boyut değişiminde koru
    let snapshot = null;
    if (canvas.width > 0 && canvas.height > 0) {
      snapshot = document.createElement('canvas');
      snapshot.width = canvas.width;
      snapshot.height = canvas.height;
      snapshot.getContext('2d').drawImage(canvas, 0, 0);
    }
    canvas.width = content.offsetWidth;
    canvas.height = content.offsetHeight;
    if (snapshot) {
      ctx.drawImage(snapshot, 0, 0, canvas.width, canvas.height);
    }
  }
}

let pendingStrokeSegments = [];
let strokeFlushTimer = null;

function flushSyncedDrawSegments() {
  strokeFlushTimer = null;
  if (pendingStrokeSegments.length === 0 || !isCurrentDocOwner()) {
    pendingStrokeSegments = [];
    return;
  }
  const segments = pendingStrokeSegments.splice(0, pendingStrokeSegments.length);
  docDrawHistory.push(...segments);
  if (docDrawHistory.length > 400) docDrawHistory = docDrawHistory.slice(-400);
  publishRoomBroadcast({
    action: 'DOC_DRAW',
    docId: activeSyncedDocState && activeSyncedDocState.docId,
    presenterPeerId: myPeerId,
    segments
  }, 1);
}

function drawSegmentOnCanvas(nx1, ny1, nx2, ny2, tool, color) {
  if (!canvas.width || !canvas.height) return;
  ctx.beginPath();
  ctx.moveTo(nx1 * canvas.width, ny1 * canvas.height);
  ctx.lineTo(nx2 * canvas.width, ny2 * canvas.height);
  if (tool === 'highlight') {
    ctx.strokeStyle = "rgba(250, 204, 21, 0.4)";
    ctx.lineWidth = 16;
    ctx.lineCap = "square";
  } else {
    ctx.strokeStyle = color || "#ef4444";
    ctx.lineWidth = 3.5;
    ctx.lineCap = "round";
  }
  ctx.stroke();
}

function beginCanvasDraw(e) {
  if (!isCurrentDocOwner() || docTool === 'pan' || (e.touches && e.touches.length >= 2)) return;
  if (e.cancelable && e.touches) e.preventDefault();
  resizeAnnotationCanvas();
  isDrawing = true;
  const pt = getEventPoint(e);
  const rect = canvas.getBoundingClientRect();
  const scaleX = rect.width > 0 ? (canvas.width / rect.width) : (1 / docScale);
  const scaleY = rect.height > 0 ? (canvas.height / rect.height) : (1 / docScale);
  lastX = (pt.x - rect.left) * scaleX;
  lastY = (pt.y - rect.top) * scaleY;
}

function moveCanvasDraw(e) {
  if (!isDrawing || docTool === 'pan' || (e.touches && e.touches.length >= 2)) return;
  if (e.cancelable && e.touches) e.preventDefault();
  const pt = getEventPoint(e);
  const rect = canvas.getBoundingClientRect();
  const scaleX = rect.width > 0 ? (canvas.width / rect.width) : (1 / docScale);
  const scaleY = rect.height > 0 ? (canvas.height / rect.height) : (1 / docScale);
  const currentX = (pt.x - rect.left) * scaleX;
  const currentY = (pt.y - rect.top) * scaleY;
  const strokeColor = document.getElementById('drawColor').value;

  ctx.beginPath();
  ctx.moveTo(lastX, lastY);
  ctx.lineTo(currentX, currentY);

  if (docTool === 'highlight') {
    ctx.strokeStyle = "rgba(250, 204, 21, 0.4)";
    ctx.lineWidth = 16;
    ctx.lineCap = "square";
  } else {
    ctx.strokeStyle = strokeColor;
    ctx.lineWidth = 3.5;
    ctx.lineCap = "round";
  }
  ctx.stroke();

  if (isCurrentDocOwner() && canvas.width > 0 && canvas.height > 0) {
    pendingStrokeSegments.push([
      Number((lastX / canvas.width).toFixed(4)),
      Number((lastY / canvas.height).toFixed(4)),
      Number((currentX / canvas.width).toFixed(4)),
      Number((currentY / canvas.height).toFixed(4)),
      docTool,
      strokeColor
    ]);
    if (!strokeFlushTimer) {
      strokeFlushTimer = setTimeout(flushSyncedDrawSegments, 65);
    }
  }

  lastX = currentX;
  lastY = currentY;
}

function endCanvasDraw() {
  isDrawing = false;
  if (pendingStrokeSegments.length > 0) {
    flushSyncedDrawSegments();
  }
}

canvas.addEventListener('mousedown', beginCanvasDraw);
canvas.addEventListener('mousemove', moveCanvasDraw);
canvas.addEventListener('mouseup', endCanvasDraw);
canvas.addEventListener('mouseleave', endCanvasDraw);
canvas.addEventListener('touchstart', beginCanvasDraw, { passive: false });
canvas.addEventListener('touchmove', moveCanvasDraw, { passive: false });
canvas.addEventListener('touchend', endCanvasDraw);
canvas.addEventListener('touchcancel', endCanvasDraw);

function clearDrawings(skipBroadcast = false) {
  if (!skipBroadcast && !isCurrentDocOwner()) {
    showToast("Çizimleri yalnızca sunumu açan kişi temizleyebilir.");
    return;
  }
  ctx.clearRect(0, 0, canvas.width, canvas.height);
  docDrawHistory = [];
  if (!skipBroadcast && isCurrentDocOwner()) {
    publishRoomBroadcast({
      action: 'DOC_CLEAR',
      docId: activeSyncedDocState && activeSyncedDocState.docId,
      presenterPeerId: myPeerId
    }, 1);
    showToast("Çizimler temizlendi.");
  }
}

// 14. ŞEFFAF CAM SOHBET SİSTEMİ VE CANLI SINIF SENKRONİZASYONU
function syncChatHeaderNameChip(name) {
  const chip = document.getElementById('chatHeaderNameLabel');
  if (chip) chip.textContent = String(name || currentUserName || 'Katılımcı').trim() || 'Katılımcı';
}

function toggleChatPanel() {
  const drawer = document.getElementById('chatDrawer');
  const badge = document.getElementById('chatBadge');
  const footerBtn = document.getElementById('chatFooterBtn');
  if (!drawer) return;

  drawer.classList.toggle('hidden');
  const isOpen = !drawer.classList.contains('hidden');

  if (footerBtn) {
    if (isOpen) {
      footerBtn.classList.remove('bg-slate-800', 'border-slate-600');
      footerBtn.classList.add('bg-indigo-700', 'border-amber-300', 'ring-2', 'ring-amber-400/35');
    } else {
      footerBtn.classList.remove('bg-indigo-700', 'border-amber-300', 'ring-2', 'ring-amber-400/35');
      footerBtn.classList.add('bg-slate-800', 'border-slate-600');
    }
  }

  if (isOpen) {
    syncChatHeaderNameChip(currentUserName);
    unreadChatCount = 0;
    if (badge) {
      badge.classList.add('hidden');
      badge.innerText = '0';
    }
    const msgBox = document.getElementById('chatMessages');
    if (msgBox) msgBox.scrollTop = msgBox.scrollHeight;
    // Masaüstünde hemen yazmaya odakla; mobilde sanal klavyenin dersi kapatmaması için kullanıcı kutuya dokununca klavye açılır
    if (window.innerWidth >= 768) {
      const inp = document.getElementById('chatInput');
      if (inp) inp.focus();
    }
  }
}

function toggleChatGlassOpacity() {
  const drawer = document.getElementById('chatDrawer');
  const label = document.getElementById('chatOpacityToggleLabel');
  if (!drawer) return;
  const ultra = drawer.classList.toggle('chat-ultra-clear');
  if (label) label.textContent = ultra ? 'Buzlu Cam' : 'Şeffaf+';
}

function toggleChatCompactSize() {
  const drawer = document.getElementById('chatDrawer');
  const icon = document.getElementById('chatSizeToggleIcon');
  if (!drawer) return;
  const compact = drawer.classList.toggle('chat-size-compact');
  if (icon) {
    icon.className = compact ? 'fa-solid fa-expand text-[11px]' : 'fa-solid fa-compress text-[11px]';
  }
  const msgBox = document.getElementById('chatMessages');
  if (msgBox) msgBox.scrollTop = msgBox.scrollHeight;
}

function toggleChatNameEditRow() {
  const row = document.getElementById('chatNameEditRow');
  if (!row) return;
  const hidden = row.classList.toggle('hidden');
  if (!hidden) {
    const inp = document.getElementById('chatUserName');
    if (inp) {
      inp.focus();
      inp.select();
    }
  }
}

function updateChatUserName(name) {
  const trimmed = String(name || '').trim();
  if (trimmed) {
    currentUserName = trimmed;
    syncChatHeaderNameChip(trimmed);
    publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() });
    renderClassroomPresenceUI();
  }
}

function broadcastAfetSync(payload) {
  publishRoomBroadcast(payload, 1);
}

function buildInstructorWelcomeState() {
  const ownsDoc = isCurrentDocOwner() && activeSyncedDocState;
  const ownsQuiz = isCurrentQuizOwner() && activeQuizMeta && activeQuizLiveStatus !== 'idle';
  if (!isInstructor && !ownsDoc && !ownsQuiz) return null;
  return {
    currentMainView: ownsQuiz ? 'quiz' : (ownsDoc ? 'doc' : null),
    isKvkkActive: Boolean(isInstructor && isKvkkActive),
    docMeta: ownsDoc ? buildDocMetaFromState(activeSyncedDocState) : null,
    quizState: ownsQuiz ? {
      quizId: activeQuizMeta.quizId,
      hostPeerId: myPeerId,
      hostName: activeQuizMeta.hostName || currentUserName || 'Eğitmen',
      startedAt: activeQuizMeta.startedAt,
      status: activeQuizLiveStatus,
      questions: quizQuestions,
      author: quizAuthor,
      duration: quizDuration,
      remainingSec: quizTimerRemaining,
      index: currentQuizIndex,
      isAnswerRevealed,
      allAnswersMap: { ...remoteParticipantAnswers, [currentUserName]: { ...userAnswers } }
    } : null
  };
}

function applyInstructorWelcomeState(state) {
  if (!state) return;
  if (state.isKvkkActive && !isKvkkActive) {
    openKvkkBannerUI();
  }
  if (state.docMeta && !isCurrentDocOwner()) {
    applyRemoteDocMeta(state.docMeta);
  }
  if (state.quizState && state.quizState.questions && state.quizState.questions.length && !isCurrentQuizOwner()) {
    const qs = state.quizState;
    const isSameQuiz = Boolean(activeQuizMeta && activeQuizMeta.quizId === qs.quizId);
    const targetIdx = qs.index || 0;
    const targetStatus = qs.status || 'question';
    if (qs.allAnswersMap) {
      remoteParticipantAnswers = { ...remoteParticipantAnswers, ...qs.allAnswersMap };
    }
    const alreadyInExactState = isSameQuiz &&
      currentMainView === 'quiz' &&
      activeQuizLiveStatus === targetStatus &&
      currentQuizIndex === targetIdx &&
      Boolean(isAnswerRevealed) === Boolean(qs.isAnswerRevealed);

    if (!alreadyInExactState) {
      activeQuizMeta = {
        quizId: qs.quizId || `quiz_sync_${Date.now()}`,
        hostPeerId: qs.hostPeerId || null,
        hostName: qs.hostName || qs.author || 'Eğitmen',
        startedAt: qs.startedAt || Date.now(),
        questionStartedAt: Date.now()
      };
      quizQuestions = qs.questions;
      quizAuthor = qs.author || qs.hostName || quizAuthor;
      quizDuration = qs.duration || 30;
      currentQuizIndex = targetIdx;
      if (!isSameQuiz) {
        userQuizScore = 0;
        userAnswers = {};
      }
      activeQuizLiveStatus = targetStatus;
      updateQuizOwnerControlsUI();
      closeInstructorPanel();
      if (currentMainView !== 'quiz') {
        switchMainView('quiz', true);
      }
      if (targetStatus === 'finished') {
        showQuizResults();
      } else {
        renderQuizQuestion(currentQuizIndex, typeof qs.remainingSec === 'number' ? qs.remainingSec : null);
        if (qs.isAnswerRevealed) {
          revealAnswer(true);
        }
      }
    }
  }
  if (state.currentMainView && state.currentMainView !== currentMainView && !isCurrentDocOwner() && !isCurrentQuizOwner()) {
    if (state.currentMainView === 'doc' && activeSyncedDocState) {
      switchMainView('doc', true);
    } else if (state.currentMainView === 'quiz' && activeQuizLiveStatus !== 'idle') {
      switchMainView('quiz', true);
    }
  }
}

function isAuthorizedDocSender(senderPeerId, payload) {
  if (!activeSyncedDocState || !activeSyncedDocState.presenterPeerId) return true;
  if (senderPeerId && senderPeerId === activeSyncedDocState.presenterPeerId) return true;
  if (payload && payload.presenterPeerId && payload.presenterPeerId === activeSyncedDocState.presenterPeerId) return true;
  return false;
}

function isAuthorizedQuizSender(senderPeerId, payload) {
  if (!activeQuizMeta || !activeQuizMeta.hostPeerId) return true;
  if (senderPeerId && senderPeerId === activeQuizMeta.hostPeerId) return true;
  if (payload && payload.hostPeerId && payload.hostPeerId === activeQuizMeta.hostPeerId) return true;
  return false;
}

function handleIncomingAfetSync(sender, payload, senderPeerId = null) {
  if (!payload || !payload.action) return;

  switch (payload.action) {
    case 'PRESENCE_JOIN':
    case 'REQUEST_ROOM_STATE':
      if (payload.peer) {
        upsertRemotePeer(payload.peer, payload.action === 'PRESENCE_JOIN');
        const welcomeState = buildInstructorWelcomeState();
        publishDirectToPeer(payload.peer.peerId, {
          action: 'PRESENCE_WELCOME',
          peer: getMyPeerProfile(),
          roomState: welcomeState
        }, 1);
        if (isCurrentDocOwner() && activeSyncedDocState) {
          sendDocContentToTarget(payload.peer.peerId, activeSyncedDocState.docId, activeSyncedDocState.slideIndex || 0);
        }
      }
      break;

    case 'PRESENCE_WELCOME':
      if (payload.peer) {
        upsertRemotePeer(payload.peer, false);
      }
      if (payload.roomState) {
        applyInstructorWelcomeState(payload.roomState);
      }
      break;

    case 'PRESENCE_HEARTBEAT':
    case 'PRESENCE_UPDATE':
      if (payload.peer) {
        upsertRemotePeer(payload.peer, false);
      }
      break;

    case 'PRESENCE_LEAVE': {
      const pid = payload.peerId || senderPeerId;
      // Yalnızca açıkça toplantıdan ayrılanların (explicit: true) veya WebRTC'si kapanmış olanların bağlantısını kes
      if (pid && roomPeers.has(pid) && (payload.explicit || !isPeerRtcAlive(pid))) {
        const leaving = roomPeers.get(pid);
        roomPeers.delete(pid);
        closePeerConnection(pid);
        if (leaving && leaving.name) {
          removeHandFromList(leaving.name, pid);
        }
        if (activeSyncedDocState && activeSyncedDocState.presenterPeerId === pid) {
          closePresentationArea(true);
          showToast(`${(leaving && leaving.name) || 'Sunum yapan kişi'} ayrıldığı için sunum kapatıldı.`);
        }
        if (activeQuizLiveStatus !== 'idle' && activeQuizMeta && activeQuizMeta.hostPeerId === pid) {
          closeLiveQuiz(true);
          showToast(`${(leaving && leaving.name) || 'Testi başlatan eğitmen'} ayrıldığı için test kapatıldı.`);
        }
        renderClassroomPresenceUI();
      }
      break;
    }

    case 'WEBRTC_SDP':
      if (senderPeerId && payload.description) {
        handleIncomingWebRtcSdp(senderPeerId, payload.description);
      }
      break;

    case 'WEBRTC_ICE':
      if (senderPeerId && payload.candidates) {
        handleIncomingWebRtcIce(senderPeerId, payload.candidates);
      }
      break;

    case 'LIVE_SNAPSHOT':
      if (senderPeerId && payload.dataUrl) {
        applyPeerSnapshotFrame(senderPeerId, payload.dataUrl);
      }
      break;

    case 'LIVE_AUDIO_CHUNK':
      if (senderPeerId && payload.u8) {
        handleIncomingRelayAudio(senderPeerId, payload);
      }
      break;

    case 'SPEAKING_UPDATE':
      if (senderPeerId && roomPeers.has(senderPeerId)) {
        const p = roomPeers.get(senderPeerId);
        p.isSpeaking = Boolean(payload.isSpeaking);
        if (p.isSpeaking && p.isMicOn) {
          setSpeakingState(p.name, true);
        } else {
          const anyOtherSpeaking = Array.from(roomPeers.values()).find(x => x.isSpeaking && x.isMicOn);
          if (anyOtherSpeaking) {
            setSpeakingState(anyOtherSpeaking.name, true);
          } else if (!localSpeakingActive) {
            setSpeakingState("Dinleniyor...", false);
          }
        }
        renderClassroomPresenceUI();
      }
      break;

    case 'HAND_UPDATE':
      if (payload.peer) {
        upsertRemotePeer(payload.peer, false);
      } else if (senderPeerId && roomPeers.has(senderPeerId)) {
        const p = roomPeers.get(senderPeerId);
        p.isHandRaised = Boolean(payload.handRaised);
        if (p.isHandRaised) addHandToList(p.name, senderPeerId);
        else removeHandFromList(p.name, senderPeerId);
        renderClassroomPresenceUI();
      }
      if (isInstructor && payload.handRaised) {
        showToast(`${(payload.peer && payload.peer.name) || sender} söz istedi.`);
      }
      break;

    case 'CHAT_MSG':
      if (payload.text) {
        receiveChatMessage(payload.sender || sender, payload.text);
      }
      break;

    case 'KVKK_SYNC':
      toggleKvkkBanner(true, Boolean(payload.active));
      break;

    case 'DOC_META':
      if (senderPeerId !== myPeerId && payload.docMeta) {
        if (!payload.docMeta.presenterPeerId && senderPeerId) {
          payload.docMeta.presenterPeerId = senderPeerId;
        }
        const prevDocId = activeSyncedDocState && activeSyncedDocState.docId;
        applyRemoteDocMeta(payload.docMeta);
        if (activeSyncedDocState && activeSyncedDocState.docId === payload.docMeta.docId && prevDocId !== payload.docMeta.docId) {
          closeInstructorPanel();
          showToast(`${payload.docMeta.presenterName || sender} yeni bir sunum yansıttı.`);
        }
      }
      break;

    case 'DOC_SLIDE_DATA':
      if (senderPeerId !== myPeerId && !isCurrentDocOwner()) {
        applyIncomingSlideData(payload);
      }
      break;

    case 'DOC_SLIDE_CHUNK':
      if (senderPeerId !== myPeerId && !isCurrentDocOwner()) {
        applyIncomingSlideChunk(payload);
      }
      break;

    case 'DOC_IMAGE_CHUNK':
      if (senderPeerId !== myPeerId && !isCurrentDocOwner()) {
        applyIncomingImageChunk(payload);
      }
      break;

    case 'REQUEST_DOC_SLIDES':
      if (isCurrentDocOwner() && activeSyncedDocState && senderPeerId) {
        const reqIdx = (typeof payload.preferredIndex === 'number') ? payload.preferredIndex : (activeSyncedDocState.slideIndex || 0);
        if (activeSyncedDocState.docType === 'pptx') {
          const reqSlide = activeSyncedDocState.slides && activeSyncedDocState.slides[reqIdx];
          if (reqSlide && reqSlide._renderingLocalPdf && activePdfContext && activePdfContext.docId === activeSyncedDocState.docId) {
            ensurePdfPageReady(activeSyncedDocState.docId, reqIdx, senderPeerId);
          } else {
            sendSingleSlideToTarget(senderPeerId, activeSyncedDocState.docId, reqIdx, 0);
          }
        } else {
          sendDocContentToTarget(senderPeerId, activeSyncedDocState.docId, reqIdx);
        }
      }
      break;

    case 'DOC_STATE':
      if (senderPeerId !== myPeerId && payload.docState && !isCurrentDocOwner()) {
        if (!payload.docState.presenterPeerId && senderPeerId) {
          payload.docState.presenterPeerId = senderPeerId;
        }
        applyRemoteDocState(payload.docState);
        closeInstructorPanel();
        showToast(`${payload.docState.presenterName || sender} yeni bir sunum yansıttı.`);
      }
      break;

    case 'DOC_SLIDE':
      if (senderPeerId !== myPeerId && !isCurrentDocOwner() && isAuthorizedDocSender(senderPeerId, payload) && typeof payload.slideIndex === 'number') {
        if (activeSyncedDocState && activeSyncedDocState.docType === 'pptx') {
          activeSyncedDocState.slideIndex = payload.slideIndex;
          saveDocStateCache(activeSyncedDocState);
        }
        if (pptxParsedSlides[payload.slideIndex] && pptxParsedSlides[payload.slideIndex]._pendingSync && activeSyncedDocState) {
          requestDocSlidesFromRoom(activeSyncedDocState.docId, payload.slideIndex);
        }
        renderPptxSlide(payload.slideIndex);
        if (currentMainView !== 'doc' && activeQuizLiveStatus === 'idle') {
          switchMainView('doc', true);
        }
      }
      break;

    case 'DOC_DRAW':
      if (senderPeerId !== myPeerId && !isCurrentDocOwner() && isAuthorizedDocSender(senderPeerId, payload) && Array.isArray(payload.segments)) {
        docDrawHistory.push(...payload.segments);
        if (docDrawHistory.length > 400) docDrawHistory = docDrawHistory.slice(-400);
        resizeAnnotationCanvas();
        payload.segments.forEach(seg => {
          if (Array.isArray(seg) && seg.length >= 6) {
            drawSegmentOnCanvas(seg[0], seg[1], seg[2], seg[3], seg[4], seg[5]);
          }
        });
      }
      break;

    case 'DOC_CLEAR':
      if (senderPeerId !== myPeerId && !isCurrentDocOwner() && isAuthorizedDocSender(senderPeerId, payload)) {
        clearDrawings(true);
      }
      break;

    case 'DOC_REMOVE':
      if (senderPeerId !== myPeerId && !isCurrentDocOwner() && isAuthorizedDocSender(senderPeerId, payload)) {
        const pName = (activeSyncedDocState && activeSyncedDocState.presenterName) || sender;
        removeLoadedPresentation(true);
        showToast(`${pName} sunumu / dosyayı kaldırdı.`);
      }
      break;

    case 'DOC_CLOSE':
      if (senderPeerId !== myPeerId && !isCurrentDocOwner() && isAuthorizedDocSender(senderPeerId, payload)) {
        const pName = (activeSyncedDocState && activeSyncedDocState.presenterName) || sender;
        closePresentationArea(true);
        showToast(`${pName} sunum ekranını kapattı.`);
      }
      break;

    case 'MOD_COMMAND':
      if (payload.command === 'MUTE' || payload.command === 'MUTE_ALL') {
        if (isMicOn && (!isInstructor || payload.command === 'MUTE')) {
          stopLocalAudio();
          showToast("Eğitmen mikrofonunuzu kapattı.");
        }
      } else if (payload.command === 'DISABLE_CAM') {
        if (isCamOn) {
          stopLocalCamera();
          showToast("Eğitmen kameranızı kapattı.");
        }
      } else if (payload.command === 'GRANT_SPEECH') {
        isHandRaised = false;
        updateHandUI(false);
        showToast("Eğitmen size söz hakkı verdi. Mikrofonunuzu açabilirsiniz.");
        if (!isMicOn) openDeviceConfirmModal('mic');
      } else if (payload.command === 'KICK') {
        leaveMeetingWithNotice("Eğitmen tarafından toplantıdan çıkarıldınız.");
      }
      break;

    case 'QUIZ_START':
      if (senderPeerId !== myPeerId && !isCurrentQuizOwner()) {
        activeQuizMeta = {
          quizId: payload.quizId || `quiz_${Date.now()}`,
          hostPeerId: payload.hostPeerId || senderPeerId || null,
          hostName: payload.hostName || payload.author || sender || 'Eğitmen',
          startedAt: payload.startedAt || Date.now(),
          questionStartedAt: payload.questionStartedAt || Date.now()
        };
        if (payload.questions && payload.questions.length) {
          quizQuestions = payload.questions;
        }
        if (payload.author) {
          quizAuthor = payload.author;
        }
        quizDuration = payload.duration || 30;
        currentQuizIndex = payload.index || 0;
        userQuizScore = 0;
        userAnswers = {};
        remoteParticipantAnswers = {};
        activeQuizLiveStatus = 'question';
        closeInstructorPanel();
        updateQuizOwnerControlsUI();
        switchMainView('quiz', true);
        showToast(`${activeQuizMeta.hostName} canlı değerlendirme testini başlattı!`);
      }
      break;

    case 'QUIZ_NEXT':
      if (senderPeerId !== myPeerId && !isCurrentQuizOwner() && isAuthorizedQuizSender(senderPeerId, payload)) {
        if (payload.duration) quizDuration = payload.duration;
        currentQuizIndex = payload.index || 0;
        activeQuizLiveStatus = 'question';
        if (currentMainView !== 'quiz') {
          switchMainView('quiz', true);
        } else {
          renderQuizQuestion(currentQuizIndex);
        }
      }
      break;

    case 'QUIZ_REVEAL':
      if (senderPeerId !== myPeerId && !isCurrentQuizOwner() && isAuthorizedQuizSender(senderPeerId, payload)) {
        revealAnswer(true);
      }
      break;

    case 'QUIZ_FINISH':
      if (senderPeerId !== myPeerId && !isCurrentQuizOwner() && isAuthorizedQuizSender(senderPeerId, payload)) {
        if (payload.allAnswersMap) {
          remoteParticipantAnswers = { ...remoteParticipantAnswers, ...payload.allAnswersMap };
        }
        activeQuizLiveStatus = 'finished';
        if (currentMainView !== 'quiz') switchMainView('quiz', true);
        showQuizResults();
      }
      break;

    case 'QUIZ_CLOSE':
      if (senderPeerId !== myPeerId && !isCurrentQuizOwner() && isAuthorizedQuizSender(senderPeerId, payload)) {
        closeLiveQuiz(true);
        showToast("Değerlendirme testi kapatıldı.");
      }
      break;

    case 'QUIZ_ANSWER': {
      const answerUser = (payload.user || sender || "Katılımcı").trim();
      const qIdx = Number(payload.qIndex);
      if (!Number.isNaN(qIdx) && payload.option) {
        if (!remoteParticipantAnswers[answerUser]) {
          remoteParticipantAnswers[answerUser] = {};
        }
        remoteParticipantAnswers[answerUser][qIdx] = payload.option;
      }
      if (isCurrentQuizOwner()) {
        showToast(`${answerUser} "${payload.option}" şıkkını işaretledi.`);
      }
      break;
    }

    case 'VIEW_SWITCH':
      if (senderPeerId !== myPeerId && payload.view) {
        const senderOwnsDoc = activeSyncedDocState && activeSyncedDocState.presenterPeerId === senderPeerId;
        const senderOwnsQuiz = activeQuizMeta && activeQuizMeta.hostPeerId === senderPeerId;
        const noActiveLock = !activeSyncedDocState && activeQuizLiveStatus === 'idle';
        if (senderOwnsDoc || senderOwnsQuiz || (noActiveLock && !isInstructor)) {
          switchMainView(payload.view, true);
        }
      }
      break;

    case 'LESSON_ENDED':
      try {
        localStorage.removeItem('afet_active_class_code');
        localStorage.removeItem('afet_global_active_session');
        sessionStorage.removeItem('afet_active_class_code');
      } catch (e) {}
      leaveMeetingWithNotice("Eğitmen canlı dersi sonlandırdı. Katılımınız ve duyarlılığınız için teşekkür ederiz.");
      break;
  }
}

function sendChatMessage() {
  const input = document.getElementById('chatInput');
  const text = input.value.trim();
  const userName = document.getElementById('chatUserName').value.trim() || currentUserName;
  if (!text) return;

  const senderLabel = isInstructor ? `${userName} (Eğitmen)` : userName;
  publishRoomBroadcast({ action: 'CHAT_MSG', sender: senderLabel, text });
  appendChatMessage(senderLabel, text, true);
  input.value = "";
}

function receiveChatMessage(sender, text) {
  if (typeof text === 'string' && text.startsWith('[AFET_SYNC]')) {
    try {
      const payload = JSON.parse(text.substring(11));
      handleIncomingAfetSync(sender, payload);
    } catch(e) {}
    return;
  }

  appendChatMessage(sender, text, false);
  const drawer = document.getElementById('chatDrawer');
  if (drawer && drawer.classList.contains('hidden')) {
    unreadChatCount++;
    const badge = document.getElementById('chatBadge');
    if (badge) {
      badge.innerText = unreadChatCount;
      badge.classList.remove('hidden');
    }
  }
}

function appendChatMessage(name, text, isMe) {
  const container = document.getElementById('chatMessages');
  if (!container) return;
  const time = new Date().toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' });
  const div = document.createElement('div');
  div.className = `flex flex-col ${isMe ? 'items-end' : 'items-start'}`;

  const isInstructorMsg = String(name || '').includes('(Eğitmen)');
  const header = document.createElement('div');
  header.className = 'flex items-center gap-1.5 mb-0.5 px-1.5 py-0.5 rounded-full bg-slate-950/45 backdrop-blur-xs';

  const nameSpan = document.createElement('span');
  nameSpan.className = `text-[10.5px] font-extrabold tracking-wide chat-readable-text ${isMe ? 'text-amber-200' : (isInstructorMsg ? 'text-indigo-200' : 'text-sky-200')}`;
  nameSpan.textContent = name;

  const timeSpan = document.createElement('span');
  timeSpan.className = 'text-[9.5px] font-semibold text-slate-200/90 chat-readable-text';
  timeSpan.textContent = time;

  header.appendChild(nameSpan);
  header.appendChild(timeSpan);

  const body = document.createElement('div');
  body.className = `max-w-[88%] px-3 py-2 rounded-2xl text-[12.5px] sm:text-[13px] text-white ${isMe ? 'chat-bubble-me font-bold rounded-br-md' : 'chat-bubble-other font-semibold rounded-bl-md'} leading-snug whitespace-pre-wrap break-words chat-readable-text`;
  body.textContent = text;

  div.appendChild(header);
  div.appendChild(body);
  container.appendChild(div);
  container.scrollTop = container.scrollHeight;
}

// Katılımcı Yönetimleri (Gerçek Cihazlar Arası Komut Gönderir)
function muteUser(userName, btn, peerId = null) {
  if (peerId) {
    publishDirectToPeer(peerId, { action: 'MOD_COMMAND', command: 'MUTE' });
    if (roomPeers.has(peerId)) roomPeers.get(peerId).isMicOn = false;
  }
  showToast(`${userName} kullanıcısının mikrofonu kapatıldı.`);
  renderClassroomPresenceUI();
}

function disableUserCam(userName, btn, peerId = null) {
  if (peerId) {
    publishDirectToPeer(peerId, { action: 'MOD_COMMAND', command: 'DISABLE_CAM' });
    if (roomPeers.has(peerId)) roomPeers.get(peerId).isCamOn = false;
  }
  showToast(`${userName} kullanıcısının kamerası kapatıldı.`);
  renderClassroomPresenceUI();
}

function muteAllParticipants() {
  publishRoomBroadcast({ action: 'MOD_COMMAND', command: 'MUTE_ALL' });
  roomPeers.forEach(p => { if (!p.isInstructor) p.isMicOn = false; });
  renderClassroomPresenceUI();
  showToast("Tüm katılımcıların sesi kapatıldı.");
}

function syncScreenShareButtonsUI(active) {
  const shareBtn = document.getElementById('screenShareBtn');
  const shareText = document.getElementById('screenShareText');
  const hdrBtn = document.getElementById('headerScreenShareBtn');
  const hdrText = document.getElementById('headerScreenShareText');
  const mobBtn = document.getElementById('mobScreenShareBtn');
  const mobText = document.getElementById('mobScreenShareText');

  if (active) {
    if (shareBtn) { shareBtn.classList.remove('bg-[#0074C8]', 'bg-indigo-700'); shareBtn.classList.add('bg-amber-600'); }
    if (shareText) shareText.innerText = "Paylaşımı Durdur";
    if (hdrBtn) hdrBtn.className = "flex items-center gap-1.5 px-2.5 py-1.5 rounded-lg text-xs font-black transition text-slate-950 bg-amber-400 hover:bg-amber-300 border border-amber-200 shadow";
    if (hdrText) hdrText.innerText = "Durdur";
    if (mobBtn) mobBtn.className = "py-1.5 px-2 rounded-xl text-xs font-black transition bg-amber-400 text-slate-950 border border-amber-200 flex items-center justify-center gap-1";
    if (mobText) mobText.innerText = "Durdur";
  } else {
    if (shareBtn) { shareBtn.classList.remove('bg-amber-600'); shareBtn.classList.add('bg-[#0074C8]'); }
    if (shareText) shareText.innerText = "Ekranımı Paylaş";
    if (hdrBtn) hdrBtn.className = "flex items-center gap-1.5 px-2.5 py-1.5 rounded-lg text-xs font-bold transition text-slate-200 hover:text-white bg-[#0074C8]/30 hover:bg-[#0074C8] border border-[#75A7CA]/35";
    if (hdrText) hdrText.innerText = "Ekran Paylaş";
    if (mobBtn) mobBtn.className = "py-1.5 px-2 rounded-xl text-xs font-bold transition bg-slate-800 text-slate-200 border border-[#0074C8]/60 flex items-center justify-center gap-1";
    if (mobText) mobText.innerText = "Ekran";
  }
}

async function toggleScreenShare() {
  if (!isInstructor) {
    showToast("Ekran paylaşımı yalnızca eğitmenler içindir.");
    return;
  }

  if (isScreenSharing) {
    stopScreenSharing();
    return;
  }

  if (!_nativeGetDisplayMedia) {
    showToast("Mobil cihazlarda ekran paylaşımı yerine 'Sunum & Belge' sekmesinden PPTX, PDF veya görsel yükleyerek tüm sınıfa canlı yansıtabilirsiniz.");
    switchMainView('doc');
    return;
  }

  try {
    try {
      _authorizedInstructorDisplayShareToken = true;
      localScreenStream = await navigator.mediaDevices.getDisplayMedia({
        video: { cursor: 'always' },
        audio: true,
        selfBrowserSurface: 'exclude',
        surfaceSwitching: 'include',
        monitorTypeSurfaces: 'include'
      });
    } catch (constraintErr) {
      _authorizedInstructorDisplayShareToken = true;
      localScreenStream = await navigator.mediaDevices.getDisplayMedia({
        video: true,
        audio: true
      });
    }
    _authorizedInstructorDisplayShareToken = false;
    isScreenSharing = true;

    const vTrack = localScreenStream.getVideoTracks()[0];
    if (vTrack) {
      vTrack.onended = () => {
        if (isScreenSharing) stopScreenSharing();
      };
    }

    syncScreenShareButtonsUI(true);

    if (typeof closeInstructorPanel === 'function') closeInstructorPanel();
    switchMainView('video');
    publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() });
    renderClassroomPresenceUI();
    syncLocalTracksToAllPeers();
    showToast("Ekran paylaşımınız başladı.");
  } catch (err) {
    showToast("Ekran paylaşımı iptal edildi.");
  }
}

function stopScreenSharing() {
  if (localScreenStream) {
    localScreenStream.getTracks().forEach(t => t.stop());
    localScreenStream = null;
  }
  isScreenSharing = false;

  syncScreenShareButtonsUI(false);

  publishRoomBroadcast({ action: 'PRESENCE_UPDATE', peer: getMyPeerProfile() });
  renderClassroomPresenceUI();
  syncLocalTracksToAllPeers();
  showToast("Ekran paylaşımı durduruldu.");
}

function refreshUserList() {
  publishRoomBroadcast({ action: 'PRESENCE_JOIN', peer: getMyPeerProfile() });
  renderClassroomPresenceUI();
  showToast("Katılımcı listesi yenilendi.");
}

function grantSpeech(name, peerId = null) {
  let targetId = peerId;
  if (!targetId) {
    roomPeers.forEach((p, pid) => {
      if (p.name === name) targetId = pid;
    });
  }
  if (targetId) {
    publishDirectToPeer(targetId, { action: 'MOD_COMMAND', command: 'GRANT_SPEECH' });
    if (roomPeers.has(targetId)) roomPeers.get(targetId).isHandRaised = false;
  }
  removeHandFromList(name, targetId);
  renderClassroomPresenceUI();
  showToast(`${name} için söz hakkı verildi.`);
}

function getHandItemId(name, peerId = null) {
  if (peerId) return 'hand-' + String(peerId).replace(/[^a-zA-Z0-9_-]/g, '');
  const normalized = String(name || 'user')
    .replace(/ğ/gi, 'g').replace(/ü/gi, 'u').replace(/ş/gi, 's')
    .replace(/ı/g, 'i').replace(/İ/g, 'I').replace(/ö/gi, 'o').replace(/ç/gi, 'c')
    .replace(/[^a-zA-Z0-9]/g, '');
  return 'hand-' + (normalized || encodeURIComponent(String(name)).replace(/%/g, '_'));
}

function addHandToList(name, peerId = null) {
  const list = document.getElementById('handList');
  const emptyMsg = document.getElementById('emptyHandMsg');
  if (!list) return;
  if (emptyMsg) emptyMsg.style.display = 'none';

  const safeName = String(name || "Katılımcı");
  const id = getHandItemId(safeName, peerId);
  if (document.getElementById(id)) return;

  const div = document.createElement('div');
  div.id = id;
  div.className = "flex items-center justify-between bg-slate-900 border border-slate-700 p-2 rounded-lg gap-2";
  div.innerHTML = `
    <span class="font-bold text-amber-300 flex items-center gap-1.5 min-w-0 flex-1 overflow-hidden">
      <i class="fa-solid fa-hand text-xs shrink-0"></i> <span class="truncate block min-w-0">${escapeHtml(safeName)}</span>
    </span>
    <button type="button" class="hand-grant-btn shrink-0 bg-emerald-600 hover:bg-emerald-500 text-white px-2.5 py-1 rounded-lg text-[10px] font-bold whitespace-nowrap">
      Söz Ver
    </button>
  `;
  div.querySelector('.hand-grant-btn').addEventListener('click', () => grantSpeech(safeName, peerId));
  list.appendChild(div);
  updateHandCount();
}

function removeHandFromList(name, peerId = null) {
  const byPeer = peerId ? document.getElementById(getHandItemId(name, peerId)) : null;
  if (byPeer) byPeer.remove();
  const byName = document.getElementById(getHandItemId(name, null));
  if (byName) byName.remove();
  updateHandCount();
}

function updateHandCount() {
  const list = document.getElementById('handList');
  if (!list) return;
  const count = list.querySelectorAll('div[id^="hand-"]').length;
  const hc = document.getElementById('handCount');
  if (hc) hc.innerText = count;
  const emptyMsg = document.getElementById('emptyHandMsg');
  if (emptyMsg) {
    emptyMsg.style.display = count === 0 ? 'block' : 'none';
  }
}

function shareWhatsApp() {
  if (!activeClassCode) {
    if (getPortalRole() === 'instructor' && isInstructorSessionAuthenticated) {
      openClassCodeSetupModal();
    } else {
      showToast("Önce eğitmen tarafından ders şifresi oluşturulmalıdır.");
    }
    return;
  }

  const currentUrl = getParticipantInviteUrl(activeClassCode);
  const msg = `🚨 Hayati Afet ve İlk Yardım Canlı Eğitimi Başladı!\n\n🔑 Ders Giriş Şifresi: ${activeClassCode}\n\n📲 Tek tıkla derse katılmak için tıklayın:\n${currentUrl}\n\n(Açılan sayfada adınızı ve soyadınızı yazarak doğrudan derse katılabilirsiniz. Ders şifresi bağlantıyla otomatik tanımlanacaktır).`;
  const url = `https://api.whatsapp.com/send?text=${encodeURIComponent(msg)}`;
  window.open(url, '_blank');
}

function parseUrlCode() {
  const hash = window.location.hash.replace('#', '').trim();
  if (!hash) return null;
  if (hash.startsWith('code=')) {
    return decodeURIComponent(hash.substring(5)).trim();
  }
  if (hash.includes('code=')) {
    const parts = hash.split('code=');
    return decodeURIComponent(parts[1].split('&')[0]).trim();
  }
  if (!hash.includes('/') && !hash.includes('&') && !hash.includes('=')) {
    return decodeURIComponent(hash).trim();
  }
  return null;
}

function initClassCodeFromUrlOrStorage() {
  loadActiveSessionsFromStorage();
  const foundCode = getPortalRole() === 'instructor'
    ? (parseUrlCode() || (() => { try { return sessionStorage.getItem('afet_active_class_code'); } catch (e) { return null; } })())
    : readLocalStoredActiveSession();

  if (foundCode) {
    activeClassCode = foundCode.toUpperCase();
    isClassCodeCreated = true;
    hideClassCodeBtnPermanently();

    const deskDisplay = document.getElementById('deskClassCodeDisplay');
    if (deskDisplay) deskDisplay.innerText = activeClassCode;

    const waBtn = document.getElementById('whatsappShareBtn');
    if (waBtn) {
      waBtn.classList.add('ring-2', 'ring-emerald-400');
    }
  }

  if (getPortalRole() === 'instructor') {
    startActiveSessionsDirectoryWatcher();
  } else if (!foundCode) {
    // Katılımcı sayfasında arka planda aktif yayını tara
    probeGlobalActiveSession(1800).then((remoteCode) => {
      if (remoteCode && !hasJoinedMeeting && !activeClassCode) {
        applyDiscoveredActiveSession(remoteCode);
      }
    }).catch(() => {});
  }

  updateJoinModalState();
}

function leaveMeeting() {
  leaveMeetingWithNotice("Afet ve ilk yardım bilinci hayat kurtarır. Katıldığınız için teşekkür ederiz.");
}

function leaveMeetingWithNotice(notice) {
  hasJoinedMeeting = false;
  stopQuizTimer();
  stopAllCameraStreams(false);
  if (localLiveAudioStream) {
    localLiveAudioStream.getTracks().forEach(t => t.stop());
    localLiveAudioStream = null;
  }
  if (localScreenStream) {
    localScreenStream.getTracks().forEach(t => t.stop());
    localScreenStream = null;
  }
  if (previewTestStream) {
    previewTestStream.getTracks().forEach(t => t.stop());
    previewTestStream = null;
  }
  if (virtualBgTestStream) {
    virtualBgTestStream.getTracks().forEach(t => t.stop());
    virtualBgTestStream = null;
  }
  if (webAudioAnimId) {
    cancelAnimationFrame(webAudioAnimId);
    webAudioAnimId = null;
  }
  revokeCurrentDocUrls();
  disconnectFromLiveRoom(true);
  document.body.innerHTML = `
    <div class="h-screen w-screen bg-[#021329] flex flex-col items-center justify-center p-6 text-center">
      <div class="w-24 h-24 rounded-full bg-white p-1 shadow-2xl ring-4 ring-[#75A7CA]/50 mb-4 overflow-hidden flex items-center justify-center">
        <img src="tagep-logo.png" alt="TAGEP" class="w-full h-full object-contain rounded-full">
      </div>
      <h1 class="text-2xl sm:text-3xl font-black text-white mb-2">Eğitimden Ayrıldınız</h1>
      <p class="text-[#75A7CA] max-w-md text-sm sm:text-base mb-6">
        ${escapeHtml(notice)}
      </p>
      <button onclick="location.reload()" class="bg-[#0074C8] hover:bg-[#0B86DF] text-white font-bold py-3 px-8 rounded-xl text-base shadow-lg">
        Tekrar Katıl
      </button>
    </div>
  `;
}

let toastHideTimer = null;
function showToast(message) {
  const toast = document.getElementById('toast');
  const toastMsg = document.getElementById('toastMsg');
  if (!toast || !toastMsg) return;
  toastMsg.innerText = message;
  toast.classList.remove('hidden');
  if (toastHideTimer) clearTimeout(toastHideTimer);
  toastHideTimer = setTimeout(() => {
    toast.classList.add('hidden');
  }, 3500);
}

window.addEventListener('pagehide', () => {
  pauseDocMediaPlayback();
  if (hasJoinedMeeting) {
    try { publishRoomBroadcast({ action: 'PRESENCE_LEAVE', peerId: myPeerId, explicit: true }, 1); } catch (e) {}
  }
});

document.addEventListener('visibilitychange', () => {
  if (document.visibilityState === 'hidden') {
    // 1. Başka sekmeye veya programa geçildiğinde yüklü video oynatımı durdurulsun (ses çalmaya devam etmesin)
    pauseDocMediaPlayback();
    // 2. Canlı ders ses bağlantısı düşmesin diye mikrofon/konuşma motoru canlı tutulur
    ensureClassroomAudioStaysAliveInBackground();
    // 3. Telefonda / bilgisayarda arka plan uygulama değiştirici ve ekran kaydedici önizlemesini karart (ses devam eder!)
    if (hasJoinedMeeting) {
      triggerAntiCaptureShield('background', 0);
    }
  } else if (document.visibilityState === 'visible') {
    ensureClassroomAudioStaysAliveInBackground();
    if (Date.now() >= antiCaptureLockUntil) {
      const shield = document.getElementById('antiCaptureShield');
      if (shield) shield.classList.add('hidden');
    }
    if (hasJoinedMeeting) {
      publishRoomBroadcast({ action: 'PRESENCE_HEARTBEAT', peer: getMyPeerProfile() }, 0);
      renderClassroomPresenceUI();
      if (currentMainView === 'doc') fitDocToViewport();
      if (currentMainView === 'quiz') fitQuizToViewport();
    }
  }
});

window.addEventListener('blur', () => {
  if (hasJoinedMeeting) {
    ensureClassroomAudioStaysAliveInBackground();
  }
});

window.addEventListener('focus', () => {
  if (hasJoinedMeeting) {
    ensureClassroomAudioStaysAliveInBackground();
    if (document.visibilityState === 'visible' && Date.now() >= antiCaptureLockUntil) {
      const shield = document.getElementById('antiCaptureShield');
      if (shield) shield.classList.add('hidden');
    }
  }
});

function pauseDocMediaPlayback() {
  const videoEl = document.getElementById('docVideo');
  if (videoEl && !videoEl.paused) {
    try { videoEl.pause(); } catch (e) {}
  }
}

let currentAppTheme = 'dark';
function applyAppTheme(theme, persist = true) {
  const next = theme === 'light' ? 'light' : 'dark';
  currentAppTheme = next;
  const isLight = next === 'light';
  document.body.classList.toggle('theme-light', isLight);
  if (persist) {
    try { localStorage.setItem('afet_ui_theme', next); } catch (e) {}
  }
  document.querySelectorAll('.app-theme-toggle-btn').forEach((btn) => {
    const icon = btn.querySelector('i');
    const label = btn.querySelector('span');
    if (icon) {
      icon.className = isLight
        ? 'fa-solid fa-moon text-indigo-600 text-xs'
        : 'fa-solid fa-sun text-amber-400 text-xs';
    }
    if (label) {
      label.textContent = isLight ? 'Koyu Tema' : 'Beyaz Tema';
    }
    btn.title = isLight ? 'Koyu Temaya Geç' : 'Beyaz Temaya Geç';
  });
}

function toggleAppTheme() {
  const next = document.body.classList.contains('theme-light') ? 'dark' : 'light';
  applyAppTheme(next, true);
  if (typeof showToast === 'function' && hasJoinedMeeting) {
    showToast(next === 'light' ? 'Beyaz tema aktif edildi.' : 'Koyu tema aktif edildi.');
  }
}

function initAppTheme() {
  let saved = 'dark';
  try {
    const stored = localStorage.getItem('afet_ui_theme');
    if (stored === 'light' || stored === 'dark') saved = stored;
  } catch (e) {}
  applyAppTheme(saved, false);
}

window.addEventListener('load', () => {
  initAppTheme();
  if (sessionStorage.getItem('afet_instructor_authed') === 'true') {
    isInstructorSessionAuthenticated = true;
  }
  quizQuestions = parseQuestionsFromRawText(defaultQuizRawTemplate);
  resizeAnnotationCanvas();
  initDocPinchZoomGestures();
  initClassCodeFromUrlOrStorage();
  updateDocToolbarPermissions();
  updateQuizOwnerControlsUI();
  preloadPresetBackgrounds();
  refreshCustomVirtualBgAsset();
  applyVirtualBackgroundToStage(currentVirtualBg);

  if (typeof ResizeObserver !== 'undefined') {
    const vpEl = document.getElementById('docViewport');
    if (vpEl) {
      const ro = new ResizeObserver(() => {
        if (currentMainView === 'doc') fitDocToViewport();
      });
      ro.observe(vpEl);
    }
    const qvEl = document.getElementById('quizView');
    if (qvEl) {
      const qRo = new ResizeObserver(() => {
        if (currentMainView === 'quiz') fitQuizToViewport();
      });
      qRo.observe(qvEl);
    }
    const stageEl = document.getElementById('mainCameraStage');
    if (stageEl) {
      const stageRo = new ResizeObserver(() => {
        if (hasJoinedMeeting && currentMainView === 'video') renderClassroomPresenceUI();
      });
      stageRo.observe(stageEl);
    }
  }
});

window.addEventListener('resize', () => {
  if (currentMainView === 'doc') fitDocToViewport();
  if (currentMainView === 'quiz') fitQuizToViewport();
  if (hasJoinedMeeting && currentMainView === 'video') renderClassroomPresenceUI();
  resizeAnnotationCanvas();
});
