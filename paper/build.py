"""Typeset the formulas with Tectonic, then build the paginated final PDF."""
from pathlib import Path
from io import BytesIO
import os,shutil,subprocess,tempfile,sys
from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
import reportlab

# Embed the running heads as well as the body. LATIN_REGULAR and
# LATIN_ITALIC optionally name a local pair of embeddable TTF files.
mac = Path('/System/Library/Fonts/Supplemental')
win = Path(os.environ.get('WINDIR', 'C:/Windows')) / 'Fonts'
linux = Path('/usr/share/fonts/truetype/liberation2')
vera = Path(reportlab.__file__).parent / 'fonts'
fonts = [(Path(os.getenv('LATIN_REGULAR','')), Path(os.getenv('LATIN_ITALIC',''))),
         (mac/'Times New Roman.ttf', mac/'Times New Roman Italic.ttf'),
         (win/'times.ttf', win/'timesi.ttf'),
         (linux/'LiberationSerif-Regular.ttf', linux/'LiberationSerif-Italic.ttf'),
         (vera/'Vera.ttf', vera/'VeraIt.ttf')]
reg, ital = next((a,b) for a,b in fonts if a.is_file() and b.is_file())
pdfmetrics.registerFont(TTFont('RunningRoman',str(reg)))
pdfmetrics.registerFont(TTFont('RunningItalic',str(ital)))

root=Path(__file__).resolve().parent
dst=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else root/'capacity.pdf'
tmpdir = Path(os.environ.get('PAPER_TMP', tempfile.gettempdir()))
tmpdir.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(dir=tmpdir) as tmp:
    p=Path(tmp)
    shutil.copy2(root/'capacity.tex',p/'capacity.tex')
    command=['tectonic']
    if os.environ.get('CACHED')=='1': command.append('--only-cached')
    subprocess.run(command+['capacity.tex'],cwd=p,check=True)
    inp=PdfReader(p/'capacity.pdf')
    out=PdfWriter(clone_from=inp)
    out.add_metadata({'/Author':'GPT、甄喜亮、胡涵','/Title':'一般有限偏序集的布尔格弱嵌入与容量误差',
                      '/Subject':'Weak embeddings of finite posets into Boolean lattices'})
    for j,page in enumerate(out.pages,1):
        w,h=float(page.mediabox.width),float(page.mediabox.height)
        l=26*72/25.4
        stream=BytesIO()
        c=canvas.Canvas(stream,pagesize=(w,h),invariant=1,initialFontName='RunningRoman')
        c.setFillColor(HexColor('#344350'))
        c.setStrokeColor(HexColor('#98A4A9'))
        c.setLineWidth(.35)
        if j>1:
            c.line(l,h-53,w-l,h-53)
            c.setFont('RunningItalic',9)
            c.drawString(l,h-45,'Weak embeddings of finite posets and capacity bounds')
            c.setFont('RunningRoman',9)
            c.drawRightString(w-l,h-45,'13 December 2026')
        c.setFont('RunningRoman',9)
        c.drawString(l,39,'Combinatorics     /     Research preprint')
        c.drawRightString(w-l,39,f'{j}   /   {len(out.pages)}')
        c.showPage();c.save();stream.seek(0)
        page.merge_page(PdfReader(stream).pages[0])
    if hasattr(out, 'compress_identical_objects'):
        out.compress_identical_objects()
    with dst.open('wb') as f: out.write(f)
    print(dst,len(out.pages),'pages')


