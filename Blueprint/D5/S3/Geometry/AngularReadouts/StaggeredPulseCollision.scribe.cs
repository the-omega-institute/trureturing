using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class StaggeredPulseCollisionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can two different three-segment pulse histories produce the same two squared readings when the preset labels are erased?",
        H("When two unlabeled pulse histories agree"),
        Blocks(Describe.Lean(DescribeId.Create("pulse-collision"),
            DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/StaggeredPulseCollision.pulse_collision"),
            H("Collision at a common middle projection"),
            StatementSource.FromAuthor(Disp(Seq(
                Begin, Grp(F.Id("aligned")), Amp, Forall, Sp, F.Id("x"), Comma, F.Id("v"), InMacro, Mathbb, Grp(F.Id("R")), Comma, Quad, Sp,
                Mathrm, Grp(F.Id("Coincide")), Open, F.Id("x"), Comma, F.Id("v"), Close,
                Leftrightarrow, Sp, Open, F.Id("C"), Open, F.Id("h"), Comma, F.Id("v"), Close,
                Eq, D(0), Sp, Land, Sp, F.Id("t"), F.Id("Q"), Open, F.Id("h"), Close, Eq, D(0), Close, Comma, RowBreak,
                Amp, Forall, Sp, F.Id("x"), InMacro, Mathbb, Grp(F.Id("R")), Comma, Quad, Sp,
                F.Id("p"), Open, F.Id("h"), Close, Eq, D(0), Leftrightarrow, Sp,
                Exists, Sp, F.Id("w"), Comma, Quad, Sp, D(0), Leq, Sp, F.Id("w"), Leq, D(1), Sp, Land, Sp,
                Mathrm, Grp(F.Id("Coincide")), Open, F.Id("x"), Comma, F.Id("w"), Close, End,
                Grp(F.Id("aligned"))))),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text("Write x for the single-lap phase and v for the common middle projection. The two histories have lap counts proportional to (1,1,3) and (2,1,2). Each gives the pair (m+kv)², (m−kv)². Their coefficients are m₁=cos²(x)cos(3x), k₁=sin(x)sin(3x), m₂=cos(x)cos²(2x), and k₂=sin²(2x). Equality of the unlabeled readings allows either matching of the two entries, including repeated values.")),
                Paragraph(Text("Set c=cos x, h=c², t=vch(h−1), and Q(h)=32h²−32h+7. The difference of pair means is C(h,v)=h(h−1)(8h²−7h+1)+(1−h)²(1−8h)v². The two equations on the right of the first biconditional are jointly necessary and sufficient. The proof holds for every real v and therefore applies to the physical range 0≤v≤1. In the display Coincide(x,v) compares the two unlabeled pairs at these same inputs.")),
                Paragraph(Text("In the original preset order the coordinate differences are C+2t and C−2t. In the reverse order they are C−2tQ and C+2tQ. Equality in either order therefore gives C=0 and tQ=0. Conversely these two equations make both reverse-order differences zero.")),
                Paragraph(Text("Write p(h)=h(h−1)(8h²−7h+1)Q(h). A phase allows at least one physical middle projection 0≤v≤1 exactly when h(h−1)(8h²−7h+1)Q(h)=0. When h(h−1)(8h²−7h+1)=0, choose v=0. At either root of Q take v=√((21−26h)/98). Both roots lie below 3/4 and h≥0, so the square root is real and at most one. Substitution in C gives zero, and tQ vanishes. In the other direction, a collision gives C=tQ=0. If v=0 the vanishing mean difference supplies the first three factors. Otherwise c, h, h−1, or Q must vanish, and c=0 implies h=0. The two-equation test determines whether a specified v realizes a collision.")),
                Paragraph(Text("The two preset histories and their trigonometric coefficients come from the book experiment at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7332300003."))),
            DescribeRole.Theorem))));
}
