/* Build-time validation of the actual browser decoder against every signed
   coefficient of the archive. Input is the source-derived digest manifest. */
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const crypto = require('node:crypto');
const assert = require('node:assert/strict');
const {codec, records} = JSON.parse(fs.readFileSync(0,'utf8'));
const decoder = path.resolve(__dirname,'../dist/assets/objects/habiro-worker.js');
let hash, finished;
global.self = {postMessage(message) {
  if (message.error) throw Error(message.error);
  if (message.batch) hash.update(message.batch.map(([e,c]) => e+':'+c+'\n').join(''));
  if (message.done) finished=true;
}};
vm.runInThisContext(fs.readFileSync(decoder,'utf8'),{filename:decoder});
for (const [index, meta] of Object.entries(records)) {
  hash=crypto.createHash('sha256'); finished=false;
  self.onmessage({data:{id:index,init:{codec,n:Number(index),meta},verify:true}});
  assert(finished);
  assert.equal(hash.digest('hex'),meta.sha256,'Coefficient mismatch at color '+index);
}
console.log('Decoded and verified all '+Object.keys(records).length+' archived colors.');
