using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class ClockWindowPulseMeansDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When each candidate pulse history can start at its own unknown phase, how far apart can a weighted average keep their readings?",
        H("The separation permitted by two different pulse means"),
        Blocks(Describe.Lean(DescribeId.Create("window-separation"),
            DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/ClockWindowPulseMeans.window_separation"),
            H("When a normalized clock window attains maximal uniform separation"),
            StatementSource.FromAuthor(Disp(Seq(
                Begin, Grp(F.Id("aligned")),
                Amp, Sum, Underscore, Grp(F.Id("i")), Sp, F.Id("w"), Underscore, Grp(F.Id("i")), Eq, D(1), Comma, Quad, Sp, F.Id("F"), Open, F.Id("p"), Close, Eq, Sum, Underscore, Grp(F.Id("i")), F.Id("w"), Underscore, Grp(F.Id("i")),
                F.Id("f"), Underscore, Grp(D(1,1,3)), Open, F.Id("p"), Plus, F.Id("d"), Underscore, Grp(F.Id("i")), Close, Comma, RowBreak,
                Amp, F.Id("G"), Open, F.Id("p"), Close, Eq, Sum, Underscore, Grp(F.Id("i")), F.Id("w"), Underscore, Grp(F.Id("i")),
                F.Id("f"), Underscore, Grp(D(2,1,2)), Open, F.Id("p"), Plus, F.Id("d"), Underscore, Grp(F.Id("i")), Close, Comma, RowBreak,
                Amp, Exists, Sp, F.Id("u"), Comma, F.Id("v"), Comma, Quad, Sp,
                F.Id("F"), Open, F.Id("u"), Close, Eq, Frac, Grp(D(5)), Grp(D(1,6)),
                Comma, Quad, Sp, F.Id("G"), Open, F.Id("v"), Close, Eq, Frac, Grp(D(3)), Grp(D(8)), Comma, RowBreak,
                Amp, Open, Forall, Sp, F.Id("u"), Comma, F.Id("v"), Comma, Sp, Lvert, Sp,
                F.Id("G"), Open, F.Id("v"), Close, Minus, F.Id("F"), Open, F.Id("u"), Close, Rvert,
                Geq, Frac, Grp(D(1)), Grp(D(1,6)), Close, Leftrightarrow, RowBreak,
                Amp, Quad, Sp, Forall, Sp, F.Id("p"), Comma, Quad, Sp,
                Open, F.Id("F"), Open, F.Id("p"), Close, Comma, F.Id("G"), Open, F.Id("p"), Close, Close,
                Eq, Open, Frac, Grp(D(5)), Grp(D(1,6)), Comma, Frac, Grp(D(3)), Grp(D(8)), Close,
                End, Grp(F.Id("aligned"))))),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text("At one phase (x,y), each of the two histories gives the two squared readings (m±k cos y)². Their arithmetic mean is m²+k²cos²y, giving the respective functions f₁₁₃ and f₂₁₂ in the display. For counts proportional to (1,1,3) use m=cos²x cos(3x) and k=sin x sin(3x). For (2,1,2) use m=cos x cos²(2x) and k=sin²(2x). A finite window with real weights of total mass one combines these means into the respective response functions F and G. Each offset may be any pair of phase shifts, which includes clock offsets n(α,τ) and nonnegative physical weights.")),
                Paragraph(Text("There exist independent starting phases u,v with absolute difference |G(v)−F(u)|=1/16. The selected phases satisfy F(u)=5/16 and G(v)=3/8. If every pair of starts has absolute difference at least 1/16, then F is identically 5/16 and G is identically 3/8. Conversely these two constant responses give difference exactly 1/16 at every pair of starts. Thus any such clock window has worst-case separation at most 1/16.")),
                Paragraph(Text("Average over the 16 translates formed by all subset sums of (π/2,0), (π/4,0), (π/8,0) and (0,π/2). The final shift replaces the cos²y factor by its average 1/2. In x the surviving nonconstant harmonics have angular frequencies 2, 4, 6, 8 and 10. Each changes sign under one of the first three shifts. This leaves the constants 5/16 and 3/8. Linearity and translation invariance of the calculation preserve them in every normalized window. The finite averaging identity holds at every starting phase, so integration with uniform phase measure gives the same torus means.")),
                Paragraph(Text("Each continuous response takes its own mean somewhere. If all independent starts are separated by at least 1/16, continuity preserves the ordering of the two responses throughout the connected phase space. Evaluating against a start where the other response attains its mean bounds F above by 5/16 and G below by 3/8. The finite average includes the starting phase with positive weight. A strict inequality there would make the corresponding average strict, which proves constancy.")),
                Paragraph(Text("The book gives a specific clock progression and an exact certificate for its window length at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7332768342."))),
            DescribeRole.Theorem))));
}
