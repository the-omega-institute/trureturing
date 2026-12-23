using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CompleteGraphProducts;

internal sealed class GraphSpectraDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/CompleteGraphProducts/GraphSpectra";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Tensor and Cartesian complete graph products have explicit adjacency return amplitudes.",
        H("Adjacency and spectral formulas for complete graph products"),
        Blocks(
            Paragraph(Text("The direct product uses conjunction of adjacency in the two coordinates and yields a "
                + "Kronecker product. The Cartesian product changes one coordinate along an edge and keeps the "
                + "other fixed, yielding a Kronecker sum. For the complete graph of order a + 1 with a ≥ 1, "
                + "the eigenvalues are a and −1, with diagonal projector weights 1/(a + 1) and a/(a + 1). "
                + "For a = 0, K₁ has only the eigenvalue 0, and the projector for −1 is zero. Its weight "
                + "a/(a + 1) vanishes, so the same amplitude formula applies. Tensoring the projections "
                + "gives the eight direct terms. The Cartesian walk multiplies the individual return "
                + "amplitudes at the same time.")),
            Paragraph(Text("In the formulas, K gives a complete graph of the indicated order, Direct and Box give graph "
                + "products, A gives a diagonal adjacency return amplitude, and S gives vertex sedentariness. "
                + "E(t,x) is exp(itx). P and L denote the shifted polynomial and unshifted Laurent numerator. "
                + "Eval is polynomial evaluation, Rev is reversal, Red is reduction modulo 65537, and "
                + "Exceptional is the specified residual domain.")),
            Describe.Lean(
                DescribeId.Create("triple-amplitude"),
                DeclarationHandle.Create(Module + ".triple_amplitude"),
                H("Triple amplitude"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Forall, F.Sp, F.Seq(F.Id("a"), F.Comma, F.Sp, F.Id("b"), F.Comma, F.Sp, F.Id("c")), F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Comma, F.Sp, F.Seq(F.Forall, F.Sp, F.Seq(F.Id("u")), F.InMacro, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(new Formula.FunctionCall(FormulaIdentifier.Create("Fin"), [F.Seq(F.Id("a"), F.Sp, F.Plus, F.Sp, F.D(1))]), F.Sp, F.Times, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("Fin"), [F.Seq(F.Id("b"), F.Sp, F.Plus, F.Sp, F.D(1))])), F.Close), F.Sp, F.Times, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("Fin"), [F.Seq(F.Id("c"), F.Sp, F.Plus, F.Sp, F.D(1))])), F.Comma, F.Sp, F.Seq(F.Forall, F.Sp, F.Seq(F.Id("t")), F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("R"))), F.Comma, F.Sp, F.Seq(new Formula.FunctionCall(FormulaIdentifier.Create("A"), [new Formula.FunctionCall(FormulaIdentifier.Create("Direct"), [new Formula.FunctionCall(FormulaIdentifier.Create("Direct"), [new Formula.FunctionCall(FormulaIdentifier.Create("K"), [F.Seq(F.Id("a"), F.Sp, F.Plus, F.Sp, F.D(1))]), new Formula.FunctionCall(FormulaIdentifier.Create("K"), [F.Seq(F.Id("b"), F.Sp, F.Plus, F.Sp, F.D(1))])]), new Formula.FunctionCall(FormulaIdentifier.Create("K"), [F.Seq(F.Id("c"), F.Sp, F.Plus, F.Sp, F.D(1))])]), F.Id("u"), F.Id("t")]), F.Sp, F.Eq, F.Sp, new Formula.Fraction(F.Seq(F.Seq(F.Seq(F.Seq(F.Seq(F.Seq(F.Seq(new Formula.FunctionCall(FormulaIdentifier.Create("E"), [F.Id("t"), F.Seq(F.Id("a"), F.Sp, F.Cdot, F.Sp, F.Id("b"), F.Sp, F.Cdot, F.Sp, F.Id("c"))]), F.Sp, F.Plus, F.Sp, F.Seq(F.Id("a"), F.Sp, F.Cdot, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("E"), [F.Id("t"), F.Seq(F.Minus, F.Seq(F.Open, F.Seq(F.Id("b"), F.Sp, F.Cdot, F.Sp, F.Id("c")), F.Close))]))), F.Sp, F.Plus, F.Sp, F.Seq(F.Id("b"), F.Sp, F.Cdot, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("E"), [F.Id("t"), F.Seq(F.Minus, F.Seq(F.Open, F.Seq(F.Id("a"), F.Sp, F.Cdot, F.Sp, F.Id("c")), F.Close))]))), F.Sp, F.Plus, F.Sp, F.Seq(F.Id("c"), F.Sp, F.Cdot, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("E"), [F.Id("t"), F.Seq(F.Minus, F.Seq(F.Open, F.Seq(F.Id("a"), F.Sp, F.Cdot, F.Sp, F.Id("b")), F.Close))]))), F.Sp, F.Plus, F.Sp, F.Seq(F.Seq(F.Id("a"), F.Sp, F.Cdot, F.Sp, F.Id("b")), F.Sp, F.Cdot, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("E"), [F.Id("t"), F.Id("c")]))), F.Sp, F.Plus, F.Sp, F.Seq(F.Seq(F.Id("a"), F.Sp, F.Cdot, F.Sp, F.Id("c")), F.Sp, F.Cdot, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("E"), [F.Id("t"), F.Id("b")]))), F.Sp, F.Plus, F.Sp, F.Seq(F.Seq(F.Id("b"), F.Sp, F.Cdot, F.Sp, F.Id("c")), F.Sp, F.Cdot, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("E"), [F.Id("t"), F.Id("a")]))), F.Sp, F.Plus, F.Sp, F.Seq(F.Seq(F.Id("a"), F.Sp, F.Cdot, F.Sp, F.Id("b"), F.Sp, F.Cdot, F.Sp, F.Id("c")), F.Sp, F.Cdot, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("E"), [F.Id("t"), F.Seq(F.Minus, F.Seq(F.Open, F.D(1), F.Close))]))), F.Seq(F.Seq(F.Open, F.Seq(F.Id("a"), F.Sp, F.Plus, F.Sp, F.D(1)), F.Close), F.Sp, F.Cdot, F.Sp, F.Seq(F.Open, F.Seq(F.Id("b"), F.Sp, F.Plus, F.Sp, F.D(1)), F.Close), F.Sp, F.Cdot, F.Sp, F.Seq(F.Open, F.Seq(F.Id("c"), F.Sp, F.Plus, F.Sp, F.D(1)), F.Close))))))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("The statement uses the graph and parameter conventions above."))),
                DescribeRole.Theorem))));

}
