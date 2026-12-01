using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Midline.Cayley;

internal sealed class ShiftedRadialReadoutDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Midline/Cayley/ShiftedRadialReadout.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Paired shifted Cayley radial readouts and their exceptional fibre.",
        H("Shifted Cayley Radial Readouts"),
        Blocks(Describe.Lean(
            DescribeId.Create("shifted-radial-readout-fibres"),
            DeclarationHandle.Create(Module + "same_shifted_readings_iff"),
            H("The exceptional fibre is the only source of ambiguity"),
            StatementSource.FromAuthor(FibreFormula()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("For real coordinates u and v, positive scales A and B, and a nonzero "
                    + "real shift d, write r(u, A) = u / (A + u squared). The paired observation uses "
                    + "r(u, A) and r(u - d, A).")),
                Paragraph(Text("Clearing denominators in the two differences between reports gives a "
                    + "linear system for u - v and A - B. The determinant is "),
                    Math(Multiply(F.Id("d"), Seq(Open, FibreEquation(F.Id("B"), F.Id("v")), Close))),
                    Text(". A nonsingular system and equal reports force equality in both coordinates.")),
                Paragraph(Text("On the singular fibre the readings are 1/d and -1/d. They determine "
                    + "that fibre exactly, including the reverse implication."))),
            DescribeRole.Theorem))));

    private static Formula FibreFormula()
    {
        Formula u = F.Id("u");
        Formula v = F.Id("v");
        Formula a = F.Id("A");
        Formula b = F.Id("B");
        Formula d = F.Id("d");
        Formula zero = D(0);
        Formula domain = Seq(a, Gt, zero, Comma, Sp, b, Gt, zero, Comma, Sp, d, Neq, Sp, zero);
        Formula agreement = Seq(
            Equal(Call("r", u, a), Call("r", v, b)), Sp, Land, Sp,
            Equal(Call("r", Subtract(u, d), a), Call("r", Subtract(v, d), b)));
        Formula diagonal = Seq(Open, Equal(u, v), Sp, Land, Sp, Equal(a, b), Close);
        Formula exceptional = Seq(Open,
            Equal(FibreEquation(a, u), zero), Sp, Land, Sp,
            Equal(FibreEquation(b, v), zero), Close);
        return Disp(Seq(Begin, Grp(F.Id("gathered")),
            domain, Colon, RowBreak, Grp(),
            agreement, RowBreak, Grp(),
            Leftrightarrow, Sp, diagonal, Sp, Lor, Sp, exceptional,
            End, Grp(F.Id("gathered"))));
    }

    private static Formula FibreEquation(Formula scale, Formula offset) =>
        Subtract(Add(scale, new Formula.Power(offset, D(2))), Multiply(F.Id("d"), offset));
}
