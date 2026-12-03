// سباق المعرفة - خادم متعدد اللاعبين. بدون مكتبات خارجية (WebSocket مدمج). التشغيل: node server.js
const http=require('http'),fs=require('fs'),path=require('path'),crypto=require('crypto');
const Q=require('./questions');
const PORT=process.env.PORT||3000, MAXP=10, FINISH=+process.env.FINISH||2500, MAXSPEED=300, MINSPEED=20, MAXROUNDS=30;
const T={countdown:4,choose:7,question:13,result:3.5}, NITRO_MS=5000, TIERS=[30,60,90,120];
const DATA=process.env.DATA_FILE||path.join(__dirname,'data.json');
let db={players:{}};try{db=JSON.parse(fs.readFileSync(DATA,'utf8'))}catch(e){}
let dirty=false;setInterval(()=>{if(dirty){dirty=false;fs.writeFile(DATA,JSON.stringify(db),()=>{})}},5000);
const CAR_PRICE=[0,0,400,700,1000,1600],PAINT_N=10,PAINT_PRICE=150;
const rooms=new Map(), byTok=new Map();
const now=()=>Date.now(), shuf=a=>{a=a.slice();for(let i=a.length-1;i>0;i--){const j=Math.random()*(i+1)|0;[a[i],a[j]]=[a[j],a[i]]}return a};
const clean=(s,n)=>String(s||'').replace(/[<>&"'`]/g,'').trim().slice(0,n);

// ---------- WebSocket (RFC6455 minimal) ----------
function wsSend(ws,obj){if(ws.dead)return;const d=Buffer.from(JSON.stringify(obj)),l=d.length;let h;
 if(l<126)h=Buffer.from([0x81,l]);else if(l<65536){h=Buffer.alloc(4);h[0]=0x81;h[1]=126;h.writeUInt16BE(l,2)}else{h=Buffer.alloc(10);h[0]=0x81;h[1]=127;h.writeBigUInt64BE(BigInt(l),2)}
 try{ws.socket.write(Buffer.concat([h,d]))}catch(e){}}
function wsCtl(ws,op){try{ws.socket.write(Buffer.from([0x80|op,0]))}catch(e){}}
function onUpgrade(req,socket){const key=req.headers['sec-websocket-key'];if(!key||String(key).length>40){socket.destroy();return}
 const ip=(process.env.TRUST_PROXY?String(req.headers['x-forwarded-for']||'').split(',')[0].trim():'')||req.socket.remoteAddress||'';
 {const bu=bans.get(ip);if(bu&&bu>Date.now()){socket.destroy();return}if(bu)bans.delete(ip)}if((ipc.get(ip)||0)>=12){socket.destroy();return}ipc.set(ip,(ipc.get(ip)||0)+1);socket.on('close',()=>{const n=(ipc.get(ip)||1)-1;n?ipc.set(ip,n):ipc.delete(ip)});
 socket.setTimeout(120000,()=>socket.destroy());
 const acc=crypto.createHash('sha1').update(key+'258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64');
 socket.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: '+acc+'\r\n\r\n');
 socket.setNoDelay(true);const ws={socket,ip,dead:false,tok:null,alive:true};let buf=Buffer.alloc(0),frag=null;
 socket.on('data',c=>{buf=Buffer.concat([buf,c]);if(buf.length>8192){socket.destroy();return}
  for(;;){if(buf.length<2)return;const op=buf[0]&15,fin=buf[0]&128,m=buf[1]&128;let l=buf[1]&127,o=2;
   if(l===126){if(buf.length<4)return;l=buf.readUInt16BE(2);o=4}else if(l===127){if(buf.length<10)return;l=Number(buf.readBigUInt64BE(2));o=10}
   if(!(l<=4096)){socket.destroy();return}
   const need=o+(m?4:0)+l;if(buf.length<need)return;let p=buf.slice(o+(m?4:0),need);
   if(m){const k=buf.slice(o,o+4);p=Buffer.from(p);for(let i=0;i<p.length;i++)p[i]^=k[i&3]}
   buf=buf.slice(need);
   if(op===8){socket.end();return}if(op===9){wsCtl(ws,10);continue}if(op===10){continue}
   if(op===1||op===0){frag=op===1?[p]:(frag||[]).concat([p]);if(frag.reduce((a,b)=>a+b.length,0)>2048){socket.destroy();return}if(fin){const t=Buffer.concat(frag).toString();frag=null;let j;try{j=JSON.parse(t)}catch(e){continue}try{onMsg(ws,j)}catch(e){console.error(e)}}}}});
 const close=()=>{if(ws.dead)return;ws.dead=true;onClose(ws)};socket.on('close',close);socket.on('error',close);}

function rate(ws){const t=now();ws.tb=Math.min(30,(ws.tb==null?30:ws.tb)+(t-(ws.tl||t))/1000*15);ws.tl=t;if(ws.tb<1){ws.strikes=(ws.strikes||0)+1;if(ws.strikes>40){bans.set(ws.ip,Date.now()+600000);ws.socket.destroy()}return false}ws.tb--;return true}
const ipc=new Map(),bans=new Map();setInterval(()=>{const t=Date.now();for(const[k,v]of bans)if(v<t)bans.delete(k)},60000).unref();
// ---------- ملف اللاعب ----------
function prof(tok,name){let p=db.players[tok];if(!p){p=db.players[tok]={name:name||'لاعب',games:0,wins:0,podiums:0,correct:0,wrong:0,best:0,hist:[],coins:0,cars:[0,1],paints:[],paint:{}};dirty=true}
 if(!p.cars){p.coins=p.coins||0;p.cars=[0,1];p.paints=[];p.paint={};dirty=true}
 if(name&&p.name!==name){p.name=name;dirty=true}return p}
function lb(){return Object.values(db.players).filter(p=>p.games>0).sort((a,b)=>b.wins-a.wins||b.podiums-a.podiums||b.best-a.best).slice(0,10).map(p=>({name:p.name,wins:p.wins,games:p.games,best:p.best}))}

// ---------- الغرف ----------
function code(){let c;do{c=Array.from({length:4},()=>'ABCDEFGHJKLMNPQRSTUVWXYZ'[Math.random()*24|0]).join('')}while(rooms.has(c));return c}
function mkRoom(pub){const r={code:code(),pub,phase:'lobby',players:new Map(),host:null,deadline:0,round:0,qs:null,used:new Set(),startedAt:0,timer:null,created:now(),result:null,idleSince:now()};rooms.set(r.code,r);return r}
function join(ws,r,tok,name){const old=byTok.get(tok);if(old&&old!==r.code)leave(tok);
 if(r.phase!=='lobby')return err(ws,'السباق بدأ بالفعل في هذه الغرفة');
 if(r.players.size>=MAXP&&!r.players.has(tok))return err(ws,'الغرفة ممتلئة (10 لاعبين)');
 let p=r.players.get(tok);if(!p){p={tok,pid:crypto.createHash('sha1').update('qr'+tok).digest('hex').slice(0,10),name,car:prof(tok).cars[0],paint:prof(tok).paint[prof(tok).cars[0]]||0,ready:false,ws,online:true};r.players.set(tok,p);if(!r.host)r.host=tok}else{p.ws=ws;p.online=true}
 byTok.set(tok,r.code);broadcast(r);}
function leave(tok){const c=byTok.get(tok);byTok.delete(tok);const r=rooms.get(c);if(!r)return;r.players.delete(tok);
 if(!r.players.size){killRoom(r);return}if(r.host===tok)r.host=[...r.players.keys()][0];
 if(r.phase!=='lobby'&&r.phase!=='ended')checkEarly(r);broadcast(r)}
function killRoom(r){clearTimeout(r.timer);rooms.delete(r.code);for(const t of r.players.keys())if(byTok.get(t)===r.code)byTok.delete(t)}
function err(ws,m){wsSend(ws,{t:'err',m})}
function roomList(){return [...rooms.values()].filter(r=>r.pub&&r.phase==='lobby'&&r.players.size<MAXP).map(r=>({code:r.code,n:r.players.size,host:r.players.get(r.host)?.name||''}))}
function snap(r,p){const ps=[...r.players.values()];const order=ps.slice().sort((a,b)=>(b.fin?1:0)-(a.fin?1:0)||b.dist-a.dist);
 const o={t:'room',code:r.code,pub:r.pub,phase:r.phase,host:r.players.get(r.host)?.pid,round:r.round,deadline:r.deadline,now:now(),finish:FINISH,me:p.pid,
  players:ps.map(q=>({id:q.pid,name:q.name,car:q.car,paint:q.paint||0,ready:q.ready,online:q.online,speed:Math.round(q.speed||0),dist:Math.round((q.dist||0)*10)/10,
   eff:Math.round(eff(q,now())*10)/10,nitro:(q.nitroUntil||0)>now(),tier:r.phase==='choose'?(q.tier?1:0):q.tier||0,ans:!!q.answered,pos:order.indexOf(q)+1}))};
 if(r.phase==='question'&&r.qs&&p.tier){const q=r.qs[p.tier];o.q={text:q.text,opts:q.opts,tier:p.tier,answered:!!p.answered}}
 if(r.phase==='result'||r.phase==='question')o.last=p.last||null;
 if(r.phase==='ended')o.res=r.result;return o}
function broadcast(r){for(const p of r.players.values())if(p.online)wsSend(p.ws,snap(r,p))}
const eff=(p,t)=>(p.speed||0)*((p.nitroUntil||0)>t?1.5:1)/3.6; // m/s
function setPhase(r,ph,secs){r.phase=ph;r.deadline=now()+secs*1000;clearTimeout(r.timer);r.timer=setTimeout(()=>advance(r),secs*1000);broadcast(r)}
function active(r){return [...r.players.values()].filter(p=>p.online&&!p.fin)}
function checkEarly(r){if(r.phase==='choose'&&active(r).every(p=>p.tier))advance(r);else if(r.phase==='question'&&active(r).every(p=>p.answered))advance(r)}
function startRace(r){r.phase='countdown';r.round=0;r.startedAt=now();for(const p of r.players.values()){Object.assign(p,{pts:0,speed:MINSPEED,dist:0,correct:0,wrong:0,max:0,asked:0,tier:0,answered:false,last:null,nitroUntil:0,fin:0,ready:false})}
 r.sn=0;r.tickT=now();r.tick=setInterval(()=>tick(r),100);setPhase(r,'countdown',T.countdown)}
function tick(r){const t=now(),dt=(t-r.tickT)/1000;r.tickT=t;if(r.phase==='countdown'||r.phase==='ended')return;
 for(const p of r.players.values()){if(p.fin)continue;const prev=p.dist;p.dist+=eff(p,t)*dt;if(p.dist>=FINISH){p.dist=FINISH;p.fin=t;return finish(r)}}
 if(++r.sn%2===0)broadcast(r)}
function advance(r){clearTimeout(r.timer);
 if(r.phase==='countdown'||r.phase==='result'){if(r.round>=MAXROUNDS)return finish(r);r.round++;
  r.qs={};for(const t of TIERS){const pool=Q[t].filter(x=>!r.used.has(x[0]));const q=(pool.length?pool:Q[t])[Math.random()*(pool.length||Q[t].length)|0];r.used.add(q[0]);
   const opts=shuf(q.slice(1));r.qs[t]={text:q[0],opts,ans:opts.indexOf(q[1])}}
  for(const p of r.players.values()){p.tier=0;p.answered=false;p.last=null}return setPhase(r,'choose',T.choose)}
 if(r.phase==='choose'){for(const p of r.players.values())if(!p.tier)p.tier=30;return setPhase(r,'question',T.question)}
 if(r.phase==='question'){for(const p of r.players.values())if(!p.answered&&p.tier&&!p.fin)grade(r,p,-1);return setPhase(r,'result',T.result)}}
function grade(r,p,i){const ok=i===r.qs[p.tier].ans;p.answered=true;p.asked++;let d;
 if(ok){p.correct++;p.pts=(p.pts||0)+p.tier;d=p.tier;p.speed=Math.min(MAXSPEED,(p.speed||0)+d);if(p.tier===120)p.nitroUntil=now()+NITRO_MS}
 else{p.wrong++;d=-Math.round(p.tier/2);p.speed=Math.max(MINSPEED,(p.speed||0)+d)}
 p.max=Math.max(p.max||0,p.speed);p.last={ok,picked:i,right:r.qs[p.tier].ans,delta:d,nitro:ok&&p.tier===120}}
function finish(r){if(r.phase==='ended')return;clearInterval(r.tick);clearTimeout(r.timer);const dur=Math.round((now()-r.startedAt)/1000);
 const ps=[...r.players.values()].sort((a,b)=>(b.fin?1:0)-(a.fin?1:0)||(a.fin&&b.fin?a.fin-b.fin:0)||b.dist-a.dist);
 r.result={dur,list:ps.map((p,i)=>({id:p.pid,tok:p.tok,name:p.name,car:p.car,rank:i+1,dist:Math.round(p.dist),correct:p.correct,wrong:p.wrong,asked:p.asked,max:Math.round(p.max||0),score:Math.round((p.pts||0)*10+([500,300,200][i]||100)+(p.max||0)*2)}))};
 r.result.list.forEach(x=>{const q=prof(x.tok);q.games++;if(x.rank===1)q.wins++;if(x.rank<=3)q.podiums++;q.correct+=x.correct;q.wrong+=x.wrong;q.best=Math.max(q.best,x.max);
  q.bestScore=Math.max(q.bestScore||0,x.score);q.coins=(q.coins||0)+Math.round(x.score/10);(db.scores=db.scores||[]).push({n:q.name,s:x.score,c:x.correct,d:new Date().toISOString().slice(0,10)});q.hist.unshift({d:new Date().toISOString().slice(0,16),rank:x.rank,of:ps.length,c:x.correct});q.hist.length=Math.min(q.hist.length,10)});dirty=true;
 db.scores.sort((a,b)=>b.s-a.s);db.scores.length=Math.min(db.scores.length,50);r.result.list.forEach(x=>{x.board=db.scores.findIndex(e=>e.n===x.name&&e.s===x.score)+1;delete x.tok});r.phase='ended';r.deadline=0;broadcast(r);for(const t of r.players.keys())byTok.delete(t);setTimeout(()=>killRoom(r),60000)}

function onMsg(ws,m){if(!m||typeof m!=='object'||typeof m.t!=='string')return;
 if(!rate(ws))return;
 if(m.t==='hello'){const tok=String(m.tok||'');if(!/^[a-f0-9]{16,40}$/.test(tok)||ws.tok)return;ws.tok=tok;const p=prof(tok,clean(m.name,16)||undefined);
  wsSend(ws,{t:'profile',p:{name:p.name,games:p.games,wins:p.wins,podiums:p.podiums,correct:p.correct,wrong:p.wrong,best:p.best,hist:p.hist,bestScore:p.bestScore||0,coins:p.coins,cars:p.cars,paints:p.paints,paint:p.paint}});
  const r=rooms.get(byTok.get(tok));if(r){const q=r.players.get(tok);if(q){q.ws=ws;q.online=true;broadcast(r);checkEarly(r)}}
  wsSend(ws,{t:'rooms',list:roomList()});return}
 if(!ws.tok)return;const tok=ws.tok,r=rooms.get(byTok.get(tok)),me=r&&r.players.get(tok),name=prof(tok).name;
 switch(m.t){
  case'name':prof(tok,clean(m.name,16)||'لاعب');if(me){me.name=prof(tok).name;broadcast(r)}break;
  case'buy':{const pr=prof(tok),i=m.i;if(!Number.isInteger(i))break;
   if(m.k==='car'&&i>=0&&i<6&&!pr.cars.includes(i)&&pr.coins>=CAR_PRICE[i]){pr.coins-=CAR_PRICE[i];pr.cars.push(i);dirty=true}
   else if(m.k==='paint'&&i>=1&&i<=PAINT_N&&!pr.paints.includes(i)&&pr.coins>=PAINT_PRICE){pr.coins-=PAINT_PRICE;pr.paints.push(i);dirty=true}
   else if(m.k==='use'&&Number.isInteger(m.c)&&pr.cars.includes(m.c)&&(i===0||pr.paints.includes(i))){pr.paint[m.c]=i;dirty=true}
   else return err(ws,'ما يمكن إتمام العملية (نقاط غير كافية)');
   wsSend(ws,{t:'profile',p:{name:pr.name,games:pr.games,wins:pr.wins,podiums:pr.podiums,correct:pr.correct,wrong:pr.wrong,best:pr.best,hist:pr.hist,bestScore:pr.bestScore||0,coins:pr.coins,cars:pr.cars,paints:pr.paints,paint:pr.paint}});break}
  case'rooms':wsSend(ws,{t:'rooms',list:roomList()});break;
  case'lb':wsSend(ws,{t:'lb',list:lb(),scores:(db.scores||[]).slice(0,20)});break;
  case'create':{if(rooms.size>=300)return err(ws,'السيرفر ممتلئ، حاول بعد قليل');if(now()-(ws.lastCreate||0)<3000)return err(ws,'انتظر قليلاً');ws.lastCreate=now();if(r)leave(tok);join(ws,mkRoom(m.pub===true),tok,name);break}
  case'join':{if(typeof m.code!=='string')return;const c=clean(m.code,6).toUpperCase(),x=rooms.get(c);if(!x)return err(ws,'ما في غرفة بهذا الرمز');join(ws,x,tok,name);break}
  case'quick':{if(r)leave(tok);const x=[...rooms.values()].find(x=>x.pub&&x.phase==='lobby'&&x.players.size<MAXP&&x.players.size>0)||mkRoom(true);join(ws,x,tok,name);break}
  case'leave':if(r){leave(tok);wsSend(ws,{t:'left'});wsSend(ws,{t:'rooms',list:roomList()})}break;
  case'car':if(me&&r.phase==='lobby'){{const pr=prof(tok);if(Number.isInteger(m.car)&&pr.cars.includes(m.car)){me.car=m.car;me.paint=pr.paint[m.car]||0}};broadcast(r)}break;
  case'ready':if(me&&r.phase==='lobby'){me.ready=m.r===true;broadcast(r)}break;
  case'start':if(me&&r.host===tok&&r.phase==='lobby'){const others=[...r.players.values()].filter(p=>p.tok!==tok);
    if(others.some(p=>!p.ready))return err(ws,'لازم كل اللاعبين يضغطوا "جاهز"');startRace(r)}break;
  case'tier':if(me&&r.phase==='choose'&&TIERS.includes(m.v)&&!me.fin){me.tier=m.v;broadcast(r);checkEarly(r)}break;
  case'answer':if(me&&r.phase==='question'&&me.tier&&!me.answered&&!me.fin){grade(r,me,Number.isInteger(m.i)&&m.i>=0&&m.i<4?m.i:-1);broadcast(r);checkEarly(r)}break;
 }}
function onClose(ws){if(!ws.tok)return;const r=rooms.get(byTok.get(ws.tok)),p=r&&r.players.get(ws.tok);if(!p||p.ws!==ws)return;p.online=false;
 if(r.phase==='lobby')leave(ws.tok);else{broadcast(r);checkEarly(r);setTimeout(()=>{const q=rooms.get(r.code)&&r.players.get(ws.tok);if(q&&!q.online){q.dropped=true;if(![...r.players.values()].some(x=>x.online))killRoom(r)}},90000)}}
setInterval(()=>{for(const r of rooms.values()){if(r.phase==='lobby')broadcast(r)}},4000);
setInterval(()=>{for(const r of rooms.values())for(const p of r.players.values())if(p.online&&p.ws)wsCtl(p.ws,9)},25000);

const mime={'.html':'text/html; charset=utf-8','.js':'text/javascript','.css':'text/css','.png':'image/png','.svg':'image/svg+xml'};
const srv=http.createServer((req,res)=>{const u=new URL(req.url,'http://x');
 if(u.pathname==='/favicon.ico'){res.writeHead(204);return res.end()}
 if(u.pathname==='/health'){res.end('ok');return}
 if(u.pathname==='/api/stats'){res.setHeader('Content-Type','application/json');res.end(JSON.stringify({rooms:rooms.size,players:byTok.size}));return}
 let pn;try{pn=decodeURIComponent(u.pathname)}catch(e){res.writeHead(400);return res.end()}let f=pn==='/'?'/index.html':pn;const nm=path.basename(f);if(!['index.html','config.js','three.min.js'].includes(nm)||path.dirname(f)!=='/'){res.writeHead(404);return res.end('404')}f=fs.existsSync(path.join(__dirname,'public',nm))?path.join(__dirname,'public',nm):path.join(__dirname,nm);
 fs.readFile(f,(e,d)=>{if(e){res.writeHead(404);return res.end('404')}res.writeHead(200,{'Content-Type':mime[path.extname(f)]||'text/plain','X-Content-Type-Options':'nosniff','Referrer-Policy':'no-referrer','Content-Security-Policy':"default-src 'self'; script-src 'self' 'unsafe-inline'; style-src 'unsafe-inline'; img-src 'self' data:; connect-src 'self' ws: wss:"});res.end(d)})});
srv.on('upgrade',onUpgrade);
srv.listen(PORT,()=>console.log('سباق المعرفة يعمل على المنفذ '+PORT));
