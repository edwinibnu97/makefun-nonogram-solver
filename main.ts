import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';import{join}from'node:path';
function P(t){let L=t.trim().split('\n'),[W,H]=L[0].split(' ').map(Number),c=s=>s.trim()=='0'?[]:s.trim().split(/\s+/).map(Number);return{W,H,R:L.slice(1,1+H).map(c),C:L.slice(1+H,1+H+W).map(c)}}
function S(l,c,o){
let L=l.length,k=c.length,e=new Int8Array(L+1),f=new Int8Array(L+1);
for(let i=0;i<L;i++){e[i+1]=e[i]+(l[i]==2);f[i+1]=f[i]+(l[i]==1)}
let E=(a,b)=>e[b]-e[a]==0,F=(a,b)=>f[b]-f[a]==0,W=L+1;
let w=new Uint8Array((k+1)*W);
for(let i=0;i<=L;i++)w[i]=F(0,i)?1:0;
for(let j=1;j<=k;j++){let n=c[j-1],b=j*W,p=(j-1)*W;
for(let i=1;i<=L;i++){let q=w[b+i-1]==1&&l[i-1]!=1,s=i-n;
if(!q&&s>=0&&E(s,i))q=j==1?w[s]==1:s>=1&&l[s-1]!=1&&w[p+s-1]==1;
w[b+i]=q?1:0}}
if(w[k*W+L]!=1)return!1;
let V=L+2,v=new Uint8Array((k+1)*V);
for(let i=0;i<=L;i++)v[k*V+i]=F(i,L)?1:0;
for(let j=k-1;j>=0;j--){let n=c[j],b=j*V,m=(j+1)*V;
for(let i=L-1;i>=0;i--){let q=l[i]!=1&&v[b+i+1]==1,e=i+n;
if(!q&&e<=L&&E(i,e))q=j==k-1?v[k*V+e]==1:e<L&&l[e]!=1&&v[m+e+1]==1;
v[b+i]=q?1:0}}
let m=new Int32Array(L+1);
for(let j=0;j<k;j++){let n=c[j],p=j*W,q=(j+1)*V;
for(let s=0;s+n<=L;s++){if(!E(s,s+n))continue;
let a=j==0?w[s]==1:s>=1&&l[s-1]!=1&&w[p+s-1]==1;if(!a)continue;
let e=s+n,d=j==k-1?v[k*V+e]==1:e<L&&l[e]!=1&&v[q+e+1]==1;if(!d)continue;
m[s]++;m[e]--}}
let r=0;
for(let t=0;t<L;t++){r+=m[t];let f=r>0,g=!1;
if(l[t]!=1)for(let j=0;j<=k;j++)if(w[j*W+t]==1&&v[j*V+t+1]==1){g=!0;break}
if(!f&&!g)return!1;
o[t]=f&&g?0:f?1:2}
return!0}
function Q(g,p,dr,dc,b){
let{W,H,R,C}=p,rb=new Int8Array(W),ro=new Int8Array(W),cb=new Int8Array(H),co=new Int8Array(H),w=0;
for(let z=!0;z;){z=!1;
for(let y=0;y<H;y++){if(!dr[y])continue;dr[y]=0;let u=0;
for(let x=0;x<W;x++){rb[x]=g[y*W+x];if(!rb[x])u++}
if(!u)continue;if(++w>b)return{st:2,w};
if(!S(rb,R[y],ro))return{st:0,w};
for(let x=0;x<W;x++)if(ro[x]!=rb[x]){g[y*W+x]=ro[x];dc[x]=1;z=!0}}
for(let x=0;x<W;x++){if(!dc[x])continue;dc[x]=0;let u=0;
for(let y=0;y<H;y++){cb[y]=g[y*W+x];if(!cb[y])u++}
if(!u)continue;if(++w>b)return{st:2,w};
if(!S(cb,C[x],co))return{st:0,w};
for(let y=0;y<H;y++)if(co[y]!=cb[y]){g[y*W+x]=co[y];dr[y]=1;z=!0}}}
for(let i=0;i<g.length;i++)if(!g[i])return{st:2,w};
for(let y=0;y<H;y++){for(let x=0;x<W;x++)rb[x]=g[y*W+x];
if(!S(rb,R[y],ro))return{st:0,w};
for(let x=0;x<W;x++)if(ro[x]!=rb[x])return{st:0,w}}
for(let x=0;x<W;x++){for(let y=0;y<H;y++)cb[y]=g[y*W+x];
if(!S(cb,C[x],co))return{st:0,w};
for(let y=0;y<H;y++)if(co[y]!=cb[y])return{st:0,w}}
return{st:1,w}}
function D(p){return[new Uint8Array(p.H).fill(1),new Uint8Array(p.W).fill(1)]}
function M(c,pr,o){
let L=pr.length,k=c.length,W=L+1,F=new Float64Array((k+1)*W),a=1;
for(let i=0;i<=L;i++){F[i]=a;if(i<L)a*=1-pr[i]}
for(let j=1;j<=k;j++){let n=c[j-1],b=j*W,p=(j-1)*W;
for(let i=1;i<=L;i++){let v=F[b+i-1]*(1-pr[i-1]),s=i-n;
if(s>=0){let q=1;for(let t=s;t<i;t++)q*=pr[t];
if(j==1)v+=F[s]*q;else if(s>=1)v+=F[p+s-1]*(1-pr[s-1])*q}
F[b+i]=v}}
let Z=F[k*W+L];
if(!(Z>0)){o.fill(.5);return!1}
let V=L+2,B=new Float64Array((k+1)*V);a=1;
for(let i=L;i>=0;i--){B[k*V+i]=a;if(i>0)a*=1-pr[i-1]}
for(let j=k-1;j>=0;j--){let n=c[j],b=j*V,m=(j+1)*V;
for(let i=L-1;i>=0;i--){let v=B[b+i+1]*(1-pr[i]),e=i+n;
if(e<=L){let q=1;for(let t=i;t<e;t++)q*=pr[t];
if(j==k-1)v+=q*B[k*V+e];else if(e<L)v+=q*(1-pr[e])*B[m+e+1]}
B[b+i]=v}}
let f=new Float64Array(L+1);
for(let j=0;j<k;j++){let n=c[j];
for(let s=0;s+n<=L;s++){let q=1;for(let t=s;t<s+n;t++)q*=pr[t];
let l;if(j==0)l=F[s];else{if(s<1)continue;l=F[j*W+s-1]*(1-pr[s-1])}
let e2=s+n,r;if(j==k-1)r=B[k*V+e2];else{if(e2>=L)continue;r=(1-pr[e2])*B[(j+1)*V+e2+1]}
let w2=l*q*r;f[s]+=w2;f[e2]-=w2}}
let r=0;
for(let t=0;t<L;t++){r+=f[t];o[t]=r/Z}
return!0}
function B(g,p){
let{W,H,R,C}=p,N=W*H,rM=new Float64Array(N),cM=new Float64Array(N);
for(let y=0;y<H;y++){let d=R[y].reduce((a,b)=>a+b,0)/W;for(let x=0;x<W;x++)rM[y*W+x]=d}
for(let x=0;x<W;x++){let d=C[x].reduce((a,b)=>a+b,0)/H;for(let y=0;y<H;y++)cM[y*W+x]=d}
let cl=v=>Math.min(.999,Math.max(.001,v)),mx=Math.max(W,H),pr=new Float64Array(mx),o=new Float64Array(mx),w=0;
for(let it=0;it<40;it++){let mc=0;
for(let y=0;y<H;y++){let k=!0;for(let x=0;x<W;x++)if(!g[y*W+x]){k=!1;break}
if(k)continue;
for(let x=0;x<W;x++){let s=g[y*W+x];pr[x]=s==1?1:s==2?0:cl(cM[y*W+x])}
if(!M(R[y],pr.subarray(0,W),o.subarray(0,W)))return{b:null,w};w++;
for(let x=0;x<W;x++){if(g[y*W+x])continue;
let a=o[x]*(1-pr[x]),b2=(1-o[x])*pr[x],s=a+b2,e=s==0?.5:a/s,nv=.5*rM[y*W+x]+.5*cl(e),ch=Math.abs(nv-rM[y*W+x]);if(ch>mc)mc=ch;rM[y*W+x]=nv}}
for(let x=0;x<W;x++){let k=!0;for(let y=0;y<H;y++)if(!g[y*W+x]){k=!1;break}
if(k)continue;
for(let y=0;y<H;y++){let s=g[y*W+x];pr[y]=s==1?1:s==2?0:cl(rM[y*W+x])}
if(!M(C[x],pr.subarray(0,H),o.subarray(0,H)))return{b:null,w};w++;
for(let y=0;y<H;y++){if(g[y*W+x])continue;
let a=o[y]*(1-pr[y]),b2=(1-o[y])*pr[y],s=a+b2,e=s==0?.5:a/s,nv=.5*cM[y*W+x]+.5*cl(e),ch=Math.abs(nv-cM[y*W+x]);if(ch>mc)mc=ch;cM[y*W+x]=nv}}
if(mc<.001)break}
let b=new Float64Array(N);
for(let i=0;i<N;i++){if(g[i]==1){b[i]=1;continue}if(g[i]==2){b[i]=0;continue}
let a=rM[i]*cM[i],d=(1-rM[i])*(1-cM[i]);b[i]=a+d==0?.5:a/(a+d)}
return{b,w}}
function V(p,bd){
let w=0,o=!1,sl=null;
let vs=g=>{
if(o||sl)return;
let[dr,dc]=D(p),r=Q(g,p,dr,dc,bd-w);w+=r.w;
if(w>bd){o=!0;return}
if(r.st==0)return;
if(r.st==1){sl=g;return}
let{b,w:bw}=B(g,p);w+=bw;
if(w>bd){o=!0;return}
if(!b)return;
let fx=[];
for(let i=0;i<g.length;i++)if(!g[i]&&(b[i]>.95||b[i]<.05))fx.push(i);
if(fx.length){let g2=g.slice();for(let i of fx)g2[i]=b[i]>.5?1:2;vs(g2);if(o||sl)return}
let bi=-1,bc=0;
for(let i=0;i<g.length;i++)if(!g[i]){let c=Math.abs(b[i]-.5);if(c>bc){bc=c;bi=i}}
if(bi<0)return;
let f=b[bi]>.5?1:2;
for(let v of[f,3-f]){let g2=g.slice();g2[bi]=v;vs(g2);if(o||sl)return}};
vs(new Int8Array(p.W*p.H));
return{sl,w}}
let I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(let id of readdirSync(I).sort()){let p=P(readFileSync(join(I,id,'puzzle.txt'),'utf8')),{sl,w}=V(p,200000),g=sl??new Int8Array(p.W*p.H),o='';
for(let y=0;y<p.H;y++){for(let x=0;x<p.W;x++)o+=g[y*p.W+x]==1?'#':'.';o+='\n'}
mkdirSync(join(O,id),{recursive:true});writeFileSync(join(O,id,'solution.txt'),o)}
