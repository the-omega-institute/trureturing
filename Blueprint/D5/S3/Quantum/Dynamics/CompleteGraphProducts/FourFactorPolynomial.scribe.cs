using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CompleteGraphProducts;

internal sealed class FourFactorPolynomialDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorPolynomial";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The shifted four-factor polynomial and its reduction inherit a reciprocal prime sieve.",
        H("The four-factor reciprocal polynomial"),
        Blocks(
            Paragraph(Text("For shifted orders 2 ≤ a ≤ b ≤ c ≤ d the integral numerator has leading degree (a+1)bcd. The recurrence yields the polynomial as an expanded triple numerator plus d times its reciprocal shifted by bc(d-a). The second summand has strictly lower degree. Modulo a prime dividing d, the second summand vanishes and the reciprocal is the reciprocal triple expanded by the same power substitution.")),
            Paragraph(Text("Let M denote MixedPairFloor, T denote TripleFloorEvidence, C denote FourCertificateEvidence, and H(a,b,c,d) denote 2 ≤ a ≤ b ≤ c ≤ d. F(a,b,c,d,t) is the normalized four-factor spectrum.")),
            Describe.Lean(
                DescribeId.Create("four-nonzero-sorted"),
                DeclarationHandle.Create(Module + ".four_nonzero_sorted"),
                H("Conditional sorted nonvanishing"),
                StatementSource.FromAuthor(F.Disp(F.Seq(QOrders(), F.Sp, Par(F.Seq(F.Id("M"), F.Sp, F.Land, F.Sp, F.Id("T"), F.Sp, F.Land, F.Sp, F.Id("C"), F.Sp, F.Land, F.Sp, Orders("H"))), F.Sp, F.Rightarrow, F.Sp, AtTimes(), F.Sp, Call("F", F.Id("a"), F.Id("b"), F.Id("c"), F.Id("d"), F.Id("t")), F.Sp, F.Neq, F.Sp, F.D(0)))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("The statement uses the hypotheses and conventions above."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula AtTimes() => F.Seq(F.Forall, F.Sp, F.Id("t"), F.Sp,
        F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("R"))), F.Comma);
    private static Formula QOrders() => F.Seq(F.Forall, F.Sp,
        F.Id("a"), F.Comma, F.Id("b"), F.Comma, F.Id("c"), F.Comma, F.Id("d"), F.Sp,
        F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Comma);
    private static Formula Orders(string name) => Call(name, F.Id("a"), F.Id("b"), F.Id("c"), F.Id("d"));
    private static Formula Par(Formula value) => F.Seq(F.Open, value, F.Close);
}
