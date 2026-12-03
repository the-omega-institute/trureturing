using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class TwoLevelContrastRadiusDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which endpoint conditions determine the least angular fit radius between two target levels?",
        H("The endpoint criterion for the two-level circle fit"),
        Blocks(
            Paragraph(Text("Fix any finite address set. A role selects target zero or target c on the unit circle, where c is the real contrast lift of trial t. The trial adds a common origin to its prediction shape. Let E(t) be the maximum retained circle distance, taking zero for an empty menu. The shifted trial U(t,d) moves the origin by (d−c)/2 and uses contrast d. A protocol P fixes the role table and the permitted pairs of shape and retained menu. A radius is feasible when some admitted trial at that contrast has error at most that radius.")),
            Paragraph(Text("Write A(P) if zero is feasible at contrast zero and every feasible radius at contrast one half is at least one quarter. Write L(P,s,r) if r is the attained least feasible radius at contrast s. Write B(P) if L(P,s,s/2) holds for every s in [0,1/2].")),
            Describe.Lean(DescribeId.Create("two-level-contrast-radius-endpoints"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/TwoLevelContrastRadius.two_level_fit_radius_endpoints"),
                H("Half-displacement transport and the exact endpoint criterion"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("t"), Comma, F.Id("d"), Comma, Sp, F.Id("E"), Open, F.Id("U"), Open,
                    F.Id("t"), Comma, F.Id("d"), Close, Close, Sp, Le, Sp, F.Id("E"), Open, F.Id("t"), Close, Sp,
                    Plus, Sp, Lvert, Sp, F.Id("d"), Minus, F.Id("c"), Rvert, F.Slash, D(2), Sp, Land, Sp,
                    Open, Forall, Sp, F.Id("P"), Comma, Sp, Open, F.Id("A"), Open, F.Id("P"), Close,
                    Sp, Leftrightarrow, Sp, F.Id("B"), Open, F.Id("P"), Close, Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The two roles have real relative displacements of opposite sign and the same magnitude after the origin shift. The circle metric bounds either displacement by the absolute lift displacement. The triangle inequality and maximum over the retained menu give the transport inequality. From a zero-radius trial at zero, shifting to s gives error at most s/2. Shifting any fit of radius e at s to one half gives a feasible radius at most e+(1/2−s)/2, so the quarter-turn obstruction forces e≥s/2. Applying the attained-radius conclusion at the two endpoints proves necessity.")),
                    Paragraph(Text("For a strict boundary example, permit only the shape (1/2,0,0) on three addresses with roles (0,0,1), and retain exactly the last two addresses. Their predictions coincide at the origin. The triangle inequality gives the lower bound d/2 and the midpoint attains it for d in [0,1/2]. The first address makes the shape globally nonzero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-level-contrast-radius"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/TwoLevelContrastRadius.two_level_fit_radius"),
                H("The case of an allowed zero shape"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("t"), Comma, F.Id("d"), Comma, Sp, F.Id("E"), Open, F.Id("U"), Open,
                    F.Id("t"), Comma, F.Id("d"), Close, Close, Sp, Le, Sp, F.Id("E"), Open, F.Id("t"), Close, Sp,
                    Plus, Sp, Lvert, Sp, F.Id("d"), Minus, F.Id("c"), Rvert, F.Slash, D(2), Sp, Land, Sp,
                    Open, Forall, Sp, F.Id("P"), Comma, Sp, F.Id("H"), Open, F.Id("P"), Close, Sp, Land, Sp,
                    D(0), Sp, Le, Sp, F.Id("d"), Le, Sp, D(1), F.Slash, D(2), Sp, Implies, Sp,
                    F.Id("L"), Open, F.Id("P"), Comma, F.Id("d"), Comma, F.Id("d"), F.Slash, D(2), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Here H(P) requires an allowed zero shape with some retained menu and the quarter-turn obstruction at half contrast. Using that shape at origin zero witnesses zero feasibility at contrast zero. The endpoint criterion then gives the corollary."))),
                DescribeRole.Theorem))));
}
