using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CompleteGraphProducts;

internal sealed class TripleNonvanishingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/CompleteGraphProducts/TripleNonvanishing";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Direct triple return amplitudes are nonzero when every order exceeds two.",
        H("Direct triple nonvanishing at all real times"),
        Blocks(
            Paragraph(Text("When both orders are at least three, the pair return modulus has a uniform lower bound "
                + "of 1/59 over all vertices and real times. "
                + "If the third shifted order c is at least 60, the triple recurrence is the weighted sum of "
                + "the pair amplitude at ct and c times the pair amplitude at −t, divided by c + 1. The pair "
                + "modulus is at most one, so the second summand strictly dominates the first.")),
            Paragraph(Text("For smaller shifted orders, sort the parameters. Use signed dominance when the final "
                + "spectral weight is greater than the sum of the others. A common prime divisor gives the "
                + "published sufficient case. The remaining sorted triples use the finite reciprocal "
                + "certificates. The spectrum formula transfers nonvanishing to the exact return amplitude.")),
            Paragraph(Text("In the formulas, K gives a complete graph of the indicated order, Direct and Box give graph "
                + "products, A gives a diagonal adjacency return amplitude, and S gives vertex sedentariness. "
                + "E(t,x) is exp(itx). P and L denote the shifted polynomial and unshifted Laurent numerator. "
                + "Eval is polynomial evaluation, Rev is reversal, Red is reduction modulo 65537, and "
                + "Exceptional is the specified residual domain.")),
            Describe.Lean(
                DescribeId.Create("pair-floor-of-orders"),
                DeclarationHandle.Create(Module + ".pair_floor_of_orders"),
                H("Pair floor of orders"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Forall, F.Sp, F.Seq(F.Id("a"), F.Comma, F.Sp, F.Id("b")), F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Comma, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(F.Seq(F.Open, F.Seq(F.D(2), F.Sp, F.Le, F.Sp, F.Id("a")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(F.D(2), F.Sp, F.Le, F.Sp, F.Id("b")), F.Close)), F.Close), F.Sp, F.Rightarrow, F.Sp, F.Seq(F.Forall, F.Sp, F.Seq(F.Id("u")), F.InMacro, F.Sp, F.Seq(new Formula.FunctionCall(FormulaIdentifier.Create("Fin"), [F.Seq(F.Id("a"), F.Sp, F.Plus, F.Sp, F.D(1))]), F.Sp, F.Times, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("Fin"), [F.Seq(F.Id("b"), F.Sp, F.Plus, F.Sp, F.D(1))])), F.Comma, F.Sp, F.Seq(F.Forall, F.Sp, F.Seq(F.Id("t")), F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("R"))), F.Comma, F.Sp, F.Seq(new Formula.Fraction(F.D(1), F.D(5, 9)), F.Sp, F.Le, F.Sp, new Formula.Norm(new Formula.FunctionCall(FormulaIdentifier.Create("A"), [new Formula.FunctionCall(FormulaIdentifier.Create("Direct"), [new Formula.FunctionCall(FormulaIdentifier.Create("K"), [F.Seq(F.Id("a"), F.Sp, F.Plus, F.Sp, F.D(1))]), new Formula.FunctionCall(FormulaIdentifier.Create("K"), [F.Seq(F.Id("b"), F.Sp, F.Plus, F.Sp, F.D(1))])]), F.Id("u"), F.Id("t")]))))))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Combinatorics/monterde2023sedentariness")),
                Blocks(Paragraph(Text("The statement uses the graph and parameter conventions above."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("triple-nonzero"),
                DeclarationHandle.Create(Module + ".triple_nonzero"),
                H("Triple nonzero"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Forall, F.Sp, F.Seq(F.Id("a"), F.Comma, F.Sp, F.Id("b"), F.Comma, F.Sp, F.Id("c")), F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Comma, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(F.Seq(F.Open, F.Seq(F.D(2), F.Sp, F.Le, F.Sp, F.Id("a")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(F.D(2), F.Sp, F.Le, F.Sp, F.Id("b")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(F.D(2), F.Sp, F.Le, F.Sp, F.Id("c")), F.Close)), F.Close), F.Sp, F.Rightarrow, F.Sp, F.Seq(F.Forall, F.Sp, F.Seq(F.Id("u")), F.InMacro, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(new Formula.FunctionCall(FormulaIdentifier.Create("Fin"), [F.Seq(F.Id("a"), F.Sp, F.Plus, F.Sp, F.D(1))]), F.Sp, F.Times, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("Fin"), [F.Seq(F.Id("b"), F.Sp, F.Plus, F.Sp, F.D(1))])), F.Close), F.Sp, F.Times, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("Fin"), [F.Seq(F.Id("c"), F.Sp, F.Plus, F.Sp, F.D(1))])), F.Comma, F.Sp, F.Seq(F.Forall, F.Sp, F.Seq(F.Id("t")), F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("R"))), F.Comma, F.Sp, F.Seq(new Formula.FunctionCall(FormulaIdentifier.Create("A"), [new Formula.FunctionCall(FormulaIdentifier.Create("Direct"), [new Formula.FunctionCall(FormulaIdentifier.Create("Direct"), [new Formula.FunctionCall(FormulaIdentifier.Create("K"), [F.Seq(F.Id("a"), F.Sp, F.Plus, F.Sp, F.D(1))]), new Formula.FunctionCall(FormulaIdentifier.Create("K"), [F.Seq(F.Id("b"), F.Sp, F.Plus, F.Sp, F.D(1))])]), new Formula.FunctionCall(FormulaIdentifier.Create("K"), [F.Seq(F.Id("c"), F.Sp, F.Plus, F.Sp, F.D(1))])]), F.Id("u"), F.Id("t")]), F.Sp, F.Neq, F.Sp, F.D(0)))))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("The statement uses the graph and parameter conventions above."))),
                DescribeRole.Theorem))));

}
