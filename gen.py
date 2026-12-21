#!/usr/bin/env python3
"""Generate index.html from state.json (checklist, log, written by hand as the check proceeds)
and remote.txt (progress pulled from the build machine by update.sh)."""
import json, html, os, re, sys
D = os.path.dirname(os.path.abspath(__file__))
S = json.load(open(os.path.join(D, 'state.json')))
css = open(os.path.join(D, 'style.css.part')).read()
remote = open(os.path.join(D, 'remote.txt')).read() if os.path.exists(os.path.join(D, 'remote.txt')) else ''
body = open(os.path.join(D, 'body.html')).read()

BADGE = {'done': ('ok', 'Done'), 'run': ('wait', 'Running'), 'todo': ('wait', 'To do'),
         'fail': ('bad', 'Failed'), 'note': ('wait', 'Note')}

def kv(key):
    m = re.search(r'^' + re.escape(key) + r'=(.*)$', remote, re.M)
    return m.group(1).strip() if m else ''

def subst(t):
    return re.sub(r'\{\{([\w-]+)\}\}', lambda m: html.escape(kv(m.group(1)) or '?'), t)

rows = []
for c in S['checklist']:
    cls, lab = BADGE[c['status']]
    lab = c.get('label', lab)
    rows.append(f'<tr><td><span class="badge {cls}">{lab}</span></td><td><div class="what">{subst(c["what"])}</div>\n'
                f'<div class="how">{subst(c["how"])}</div></td></tr>')
log = '\n'.join(f'<li><time>{html.escape(e["t"])}</time>{subst(e["text"])}</li>' for e in S['log'])
bcls, blab = S['badge']
pct = S.get('pct')
if pct == 'build':
    try:
        d, t = int(kv('built') or 0), int(kv('total') or 0)
        pct = round(100.0 * d / t, 1) if t else 0
    except ValueError:
        pct = 0
bar = (f'<div class="bar" aria-label="progress"><span style="width:{pct}%"></span></div>' if pct is not None else '')
stages = html.escape(kv_block := remote.split('--- stages\n', 1)[1] if '--- stages\n' in remote else '')

GTAG = """<!-- Google tag (gtag.js) -->
<script async src="https://www.googletagmanager.com/gtag/js?id=G-BBZLP8W7ZG"></script>
<script>
  window.dataLayer = window.dataLayer || [];
  function gtag(){dataLayer.push(arguments);}
  gtag('js', new Date());

  gtag('config', 'G-BBZLP8W7ZG');
</script>"""

out = f'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
{GTAG}
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(S["title"])}</title>
<meta name="description" content="{html.escape(S["description"])}">
<style>{css}</style>
</head>
<body>
<main>

<h1>{S["h1"]}</h1>
<p class="sub">{subst(S["sub"])}</p>
<p class="sub">{S["links"]}</p>

<div class="box status">
  <span class="badge {bcls}">{blab}</span>
  <div>
    <strong>Where things stand.</strong> {subst(S["where"])}
    {bar}
    <div style="font-size:.9rem;color:var(--muted)">{subst(S["note"])}</div>
  </div>
</div>

<h2>Checklist</h2>
<table class="steps">
{chr(10).join(rows)}
</table>

{subst(body)}

<h2>Log</h2>
<ul class="log" id="log">
{log}
</ul>


<footer>
{S["footer"]}
</footer>
</main>
</body>
</html>
'''
open(os.path.join(D, 'index.html'), 'w').write(out)
print('index.html written', len(out))
