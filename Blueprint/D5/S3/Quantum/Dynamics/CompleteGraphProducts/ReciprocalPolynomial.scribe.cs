using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CompleteGraphProducts;

internal sealed class ReciprocalPolynomialDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/CompleteGraphProducts/ReciprocalPolynomial";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Monic reciprocal reduction and the shifted triple spectrum connect modular coprimality to nonvanishing.",
        H("The shifted integral numerator of a direct triple"),
        Blocks(
            Paragraph(Text("For sorted shifted orders 2 ≤ a ≤ b ≤ c, the Laurent numerator has frequencies abc, −bc, "
                + "−ac, −ab, c, b, a, −1 with respective weights 1, a, b, c, ab, ac, bc, abc. Multiplication "
                + "by the phase to the power bc clears the negative exponents and gives the integral, monic "
                + "numerator with degree abc + bc. The bridge applies at every nonzero complex phase.")),
            Paragraph(Text("In the formulas, K gives a complete graph of the indicated order, Direct and Box give graph "
                + "products, A gives a diagonal adjacency return amplitude, and S gives vertex sedentariness. "
                + "E(t,x) is exp(itx). P and L denote the shifted polynomial and unshifted Laurent numerator. "
                + "Eval is polynomial evaluation, Rev is reversal, Red is reduction modulo 65537, and "
                + "Exceptional is the specified residual domain.")),
            Describe.Lean(
                DescribeId.Create("triplenumerator-eval-eq-shift"),
                DeclarationHandle.Create(Module + ".tripleNumerator_eval_eq_shift"),
                H("The shifted integral numerator of a direct triple"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Forall, F.Sp, F.Seq(F.Id("a"), F.Comma, F.Sp, F.Id("b"), F.Comma, F.Sp, F.Id("c")), F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Comma, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(F.Seq(F.Open, F.Seq(F.D(2), F.Sp, F.Le, F.Sp, F.Id("a")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(F.Id("a"), F.Sp, F.Le, F.Sp, F.Id("b")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(F.Id("b"), F.Sp, F.Le, F.Sp, F.Id("c")), F.Close)), F.Close), F.Sp, F.Rightarrow, F.Sp, F.Seq(F.Forall, F.Sp, F.Seq(F.Id("z")), F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("C"))), F.Comma, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(F.Id("z"), F.Sp, F.Neq, F.Sp, F.D(0)), F.Close), F.Sp, F.Rightarrow, F.Sp, F.Seq(new Formula.FunctionCall(FormulaIdentifier.Create("Eval"), [new Formula.FunctionCall(FormulaIdentifier.Create("P"), [F.Id("a"), F.Id("b"), F.Id("c")]), F.Id("z")]), F.Sp, F.Eq, F.Sp, F.Seq(new Formula.Power(F.Id("z"), F.Seq(F.Open, F.Seq(F.Id("b"), F.Sp, F.Cdot, F.Sp, F.Id("c")), F.Close)), F.Sp, F.Cdot, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("L"), [F.Id("a"), F.Id("b"), F.Id("c"), F.Id("z")]))))))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("The statement uses the graph and parameter conventions above."))),
                DescribeRole.Theorem))));

}
