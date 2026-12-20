const $ = id => document.getElementById(id)
const svg = (name, attrs) => {
  const node = document.createElementNS('http://www.w3.org/2000/svg', name)
  for (const [key, value] of Object.entries(attrs)) node.setAttribute(key, value)
  return node
}

for (let i = 0; i < 120; i++) {
  $('ticks').append(svg('path', {
    d: i % 5 ? 'M280 33v11' : 'M280 33v19',
    transform: `rotate(${i * 3} 280 245)`,
    'stroke-width': '2'
  }))
}

// Replay two recorded edits. No compiler or proof assistant runs in the browser.
const edits = document.querySelectorAll('.edit')
let changed = true
function showEdit() {
  const digit = changed ? 2 : 1
  const result = changed ? 'Build stopped' : 'Source proved'
  const sweep = changed ? 82 : 14
  document.body.classList.toggle('changed', changed)
  $('arc').style.strokeDasharray = `${sweep} 100`
  $('pointer').style.transform = `rotate(${sweep * 3.6}deg)`
  Array.from($('ticks').children).forEach((tick, i) => {
    tick.style.stroke = i < sweep * 1.2 ? 'var(--orange)' : i % 5 ? '#545557' : '#999'
  })
  $('digit').textContent = digit
  $('verdict').textContent = result
  $('message').textContent = `Function adds ${digit}. Rule requires adding 1. ${result}.`
  for (const button of edits) button.textContent = changed ? 'Restore +1' : 'Change to +2'
  for (const n of document.querySelectorAll('.actual')) n.textContent = changed ? '43' : '42'
  $('lean-result').textContent = changed
    ? 'The proof still passes for the old model.'
    : 'The model matches the contract here. Lean proves the model.'
  $('rattle-result').textContent = changed
    ? 'The build stops before it can emit bytecode.'
    : 'Rattle proves the function during the build.'
}
for (const button of edits) {
  button.onclick = () => {
    changed = !changed
    showEdit()
  }
}
showEdit()

const slider = $('slider')
const buttons = document.querySelectorAll('[data-x]')
function replay(x) {
  const result = calls[x]
  $('input').textContent = x
  $('result').textContent = result ?? 'revert'
  $('result').style.color = result === null ? 'var(--orange)' : ''
  $('summary').textContent = result === null
    ? 'The guard rejected 255. The call reverted with empty data.'
    : `increment(${x}) returned ${result}.` + (x === 254 ? ' This is the last input the guard admits.' : '')
  slider.value = x
  for (const button of buttons) button.setAttribute('aria-pressed', Number(button.dataset.x) === x)
}
for (const button of buttons) button.onclick = () => replay(Number(button.dataset.x))
slider.oninput = () => replay(slider.valueAsNumber)
replay(254)

const dialog = document.querySelector('dialog')
const video = document.querySelector('video')
$('watch').onclick = () => {
  dialog.showModal()
  video.play().catch(() => { video.controls = true })
}
$('close').onclick = () => dialog.close()
dialog.onclose = () => video.pause()
dialog.onclick = event => {
  if (event.target === dialog) dialog.close()
}
