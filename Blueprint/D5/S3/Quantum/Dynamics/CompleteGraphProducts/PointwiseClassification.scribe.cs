using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CompleteGraphProducts;

internal sealed class PointwiseClassificationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/CompleteGraphProducts/PointwiseClassification";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An order two factor is the exact obstruction to sedentariness for up to three factors.",
        H("Pointwise classification and positive-time zeros"),
        Blocks(
            Paragraph(Text("With an order-two factor, the direct triple frequencies occur in opposite pairs with equal "
                + "weights. The resulting real cosine sum starts at one and has zero integral over a full "
                + "period. Continuity gives a positive-time zero. The Cartesian return at π/2 vanishes in its "
                + "order-two factor.")),
            Paragraph(Text("When all direct triple orders are at least three, the return amplitude is continuous, "
                + "periodic and never vanishes. The modulus on one closed period therefore has a strictly "
                + "positive minimum. The Cartesian product uses the positive floors of its factors.")),
            Paragraph(Text("In the formulas, K gives a complete graph of the indicated order, Direct and Box give graph "
                + "products, A gives a diagonal adjacency return amplitude, and S gives vertex sedentariness. "
                + "E(t,x) is exp(itx). P and L denote the shifted polynomial and unshifted Laurent numerator. "
                + "Eval is polynomial evaluation, Rev is reversal, Red is reduction modulo 65537, and "
                + "Exceptional is the specified residual domain.")),
            Describe.Lean(
                DescribeId.Create("triple-zero-of-two"),
                DeclarationHandle.Create(Module + ".triple_zero_of_two"),
                H("Triple zero of two"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Forall, F.Sp, F.Seq(F.Id("a"), F.Comma, F.Sp, F.Id("b"), F.Comma, F.Sp, F.Id("c")), F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Comma, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(F.Seq(F.Open, F.Seq(F.D(1), F.Sp, F.Le, F.Sp, F.Id("a")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(F.D(1), F.Sp, F.Le, F.Sp, F.Id("b")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(F.D(1), F.Sp, F.Le, F.Sp, F.Id("c")), F.Close)), F.Close), F.Sp, F.Rightarrow, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(F.Seq(F.Open, F.Seq(F.Id("a"), F.Sp, F.Eq, F.Sp, F.D(1)), F.Close), F.Sp, F.Lor, F.Sp, F.Seq(F.Open, F.Seq(F.Id("b"), F.Sp, F.Eq, F.Sp, F.D(1)), F.Close), F.Sp, F.Lor, F.Sp, F.Seq(F.Open, F.Seq(F.Id("c"), F.Sp, F.Eq, F.Sp, F.D(1)), F.Close)), F.Close), F.Sp, F.Rightarrow, F.Sp, F.Seq(F.Forall, F.Sp, F.Seq(F.Id("u")), F.InMacro, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(new Formula.FunctionCall(FormulaIdentifier.Create("Fin"), [F.Seq(F.Id("a"), F.Sp, F.Plus, F.Sp, F.D(1))]), F.Sp, F.Times, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("Fin"), [F.Seq(F.Id("b"), F.Sp, F.Plus, F.Sp, F.D(1))])), F.Close), F.Sp, F.Times, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("Fin"), [F.Seq(F.Id("c"), F.Sp, F.Plus, F.Sp, F.D(1))])), F.Comma, F.Sp, F.Seq(F.Exists, F.Sp, F.Seq(F.Id("t")), F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("R"))), F.Comma, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(F.D(0), F.Sp, F.Lt, F.Sp, F.Id("t")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(new Formula.FunctionCall(FormulaIdentifier.Create("A"), [new Formula.FunctionCall(FormulaIdentifier.Create("Direct"), [new Formula.FunctionCall(FormulaIdentifier.Create("Direct"), [new Formula.FunctionCall(FormulaIdentifier.Create("K"), [F.Seq(F.Id("a"), F.Sp, F.Plus, F.Sp, F.D(1))]), new Formula.FunctionCall(FormulaIdentifier.Create("K"), [F.Seq(F.Id("b"), F.Sp, F.Plus, F.Sp, F.D(1))])]), new Formula.FunctionCall(FormulaIdentifier.Create("K"), [F.Seq(F.Id("c"), F.Sp, F.Plus, F.Sp, F.D(1))])]), F.Id("u"), F.Id("t")]), F.Sp, F.Eq, F.Sp, F.D(0)), F.Close))))))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("The statement uses the graph and parameter conventions above."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tensor-triple-sedentary-iff"),
                DeclarationHandle.Create(Module + ".tensor_triple_sedentary_iff"),
                H("Tensor triple sedentary iff"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Forall, F.Sp, F.Seq(F.Id("a"), F.Comma, F.Sp, F.Id("b"), F.Comma, F.Sp, F.Id("c")), F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Comma, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(F.Seq(F.Open, F.Seq(F.D(1), F.Sp, F.Le, F.Sp, F.Id("a")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(F.D(1), F.Sp, F.Le, F.Sp, F.Id("b")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(F.D(1), F.Sp, F.Le, F.Sp, F.Id("c")), F.Close)), F.Close), F.Sp, F.Rightarrow, F.Sp, F.Seq(F.Forall, F.Sp, F.Seq(F.Id("u")), F.InMacro, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(new Formula.FunctionCall(FormulaIdentifier.Create("Fin"), [F.Seq(F.Id("a"), F.Sp, F.Plus, F.Sp, F.D(1))]), F.Sp, F.Times, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("Fin"), [F.Seq(F.Id("b"), F.Sp, F.Plus, F.Sp, F.D(1))])), F.Close), F.Sp, F.Times, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("Fin"), [F.Seq(F.Id("c"), F.Sp, F.Plus, F.Sp, F.D(1))])), F.Comma, F.Sp, F.Seq(F.Seq(F.Open, new Formula.FunctionCall(FormulaIdentifier.Create("S"), [new Formula.FunctionCall(FormulaIdentifier.Create("Direct"), [new Formula.FunctionCall(FormulaIdentifier.Create("Direct"), [new Formula.FunctionCall(FormulaIdentifier.Create("K"), [F.Seq(F.Id("a"), F.Sp, F.Plus, F.Sp, F.D(1))]), new Formula.FunctionCall(FormulaIdentifier.Create("K"), [F.Seq(F.Id("b"), F.Sp, F.Plus, F.Sp, F.D(1))])]), new Formula.FunctionCall(FormulaIdentifier.Create("K"), [F.Seq(F.Id("c"), F.Sp, F.Plus, F.Sp, F.D(1))])]), F.Id("u")]), F.Close), F.Sp, F.Leftrightarrow, F.Sp, F.Seq(F.Open, F.Seq(F.Seq(F.Open, F.Seq(F.D(2), F.Sp, F.Le, F.Sp, F.Id("a")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(F.D(2), F.Sp, F.Le, F.Sp, F.Id("b")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(F.D(2), F.Sp, F.Le, F.Sp, F.Id("c")), F.Close)), F.Close))))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("The statement uses the graph and parameter conventions above."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("box-triple-sedentary-iff"),
                DeclarationHandle.Create(Module + ".box_triple_sedentary_iff"),
                H("Box triple sedentary iff"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Forall, F.Sp, F.Seq(F.Id("a"), F.Comma, F.Sp, F.Id("b"), F.Comma, F.Sp, F.Id("c")), F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Comma, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(F.Seq(F.Open, F.Seq(F.D(1), F.Sp, F.Le, F.Sp, F.Id("a")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(F.D(1), F.Sp, F.Le, F.Sp, F.Id("b")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(F.D(1), F.Sp, F.Le, F.Sp, F.Id("c")), F.Close)), F.Close), F.Sp, F.Rightarrow, F.Sp, F.Seq(F.Forall, F.Sp, F.Seq(F.Id("u")), F.InMacro, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(new Formula.FunctionCall(FormulaIdentifier.Create("Fin"), [F.Seq(F.Id("a"), F.Sp, F.Plus, F.Sp, F.D(1))]), F.Sp, F.Times, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("Fin"), [F.Seq(F.Id("b"), F.Sp, F.Plus, F.Sp, F.D(1))])), F.Close), F.Sp, F.Times, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("Fin"), [F.Seq(F.Id("c"), F.Sp, F.Plus, F.Sp, F.D(1))])), F.Comma, F.Sp, F.Seq(F.Seq(F.Open, new Formula.FunctionCall(FormulaIdentifier.Create("S"), [new Formula.FunctionCall(FormulaIdentifier.Create("Box"), [new Formula.FunctionCall(FormulaIdentifier.Create("Box"), [new Formula.FunctionCall(FormulaIdentifier.Create("K"), [F.Seq(F.Id("a"), F.Sp, F.Plus, F.Sp, F.D(1))]), new Formula.FunctionCall(FormulaIdentifier.Create("K"), [F.Seq(F.Id("b"), F.Sp, F.Plus, F.Sp, F.D(1))])]), new Formula.FunctionCall(FormulaIdentifier.Create("K"), [F.Seq(F.Id("c"), F.Sp, F.Plus, F.Sp, F.D(1))])]), F.Id("u")]), F.Close), F.Sp, F.Leftrightarrow, F.Sp, F.Seq(F.Open, F.Seq(F.Seq(F.Open, F.Seq(F.D(2), F.Sp, F.Le, F.Sp, F.Id("a")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(F.D(2), F.Sp, F.Le, F.Sp, F.Id("b")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(F.D(2), F.Sp, F.Le, F.Sp, F.Id("c")), F.Close)), F.Close))))))),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/AdjacencyProduct/monterde2023vertexsedentariness")),
                Blocks(Paragraph(Text("This is the three-factor case of Monterde’s Theorem 6, with factor orders "
                    + "a + 1, b + 1, and c + 1."))),
                DescribeRole.Theorem))));

}
