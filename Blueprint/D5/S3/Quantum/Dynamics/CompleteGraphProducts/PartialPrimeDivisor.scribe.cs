using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CompleteGraphProducts;

internal sealed class PartialPrimeDivisorDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/CompleteGraphProducts/PartialPrimeDivisor";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A partial prime divisor gives a uniform return floor for complete graph products.",
        H("A partial prime divisor criterion for direct products"),
        Blocks(
            Paragraph(Text("A shifted order is the order of a complete graph minus one. Fix an exceptional shifted order a ≥ 2 "
                + "and a finite list bs of shifted orders b ≥ 2. A prime p divides each b in bs, and the square of a in the residue "
                + "field modulo p differs from one. The graph in the theorem starts with the complete graph of order c + 1 and "
                + "forms successive direct products with the complete factors from l in reverse list order. In the formula, L and B denote "
                + "the lists l and bs, append adds one shifted order at the end, and Perm is list permutation. "
                + "G(c,L) and V(c,L) denote the graph and its vertex type, and A denotes the return amplitude. The permutation "
                + "hypothesis allows every factor ordering, including repetitions. "
                + "The return amplitude at a vertex is the corresponding diagonal entry of the exponential of i times the time "
                + "times the adjacency matrix.")),
            Describe.Lean(
                DescribeId.Create("product-floor-of-perm-partial-prime"),
                DeclarationHandle.Create(Module + ".productGraph_floor_of_perm_partial_prime"),
                H("One positive return floor for every factor ordering, vertex, and real time"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(
                    Paragraph(Text("If M is the product of the current shifted orders, the shifted numerator P is monic of degree 2M. "
                        + "Adding a shifted order b replaces P by P(X^b) plus b times its reciprocal multiplied by X^((b−1)M). "
                        + "The added term has smaller degree. When p divides b, both the numerator and its reciprocal reduce to "
                        + "their preceding values with X replaced by X^b.")),
                    Paragraph(Text("For the singleton a the numerator is X^(a−1) times (X^(a+1) + a) and its reciprocal is "
                        + "1 + aX^(a+1). The residue condition gives a Bézout combination of X^(a+1) + a and the reciprocal using "
                        + "the invertible constant 1 − a². The reciprocal also has constant term one. Thus the reduced "
                        + "numerator and reciprocal are coprime, and the power substitutions preserve coprimality.")),
                    Paragraph(Text("Reciprocal coprimality excludes unit-circle zeros of the integral numerator. Evaluating "
                        + "at exp(it) gives the normalized return spectrum multiplied by a phase and the product of the "
                        + "factor orders. The spectrum is continuous, periodic, and independent of the vertex and factor "
                        + "order. Its modulus has a positive minimum over one period, which gives the same floor for every ordering."))),
                DescribeRole.Theorem),
            Paragraph(Text("When p does not divide a, the criterion yields a new sufficient condition, including families whose shifted orders "
                + "have no common divisor greater than one. When p divides a, the residue hypothesis holds automatically and the "
                + "criterion overlaps Corollary 5.13 of Meagher, Monterde and Nguyen. The implication applies to "
                + "every nonempty product meeting the hypotheses, including the singleton. The unrestricted "
                + "finite-family equivalence remains open.")))));

    private static Formula Statement() => F.Disp(F.Seq(
        F.Forall, F.Sp, F.Id("a"), F.Comma, F.Id("p"), F.Sp,
        F.InMacro, F.Sp, Domain("N"), F.Comma, F.Sp,
        F.Forall, F.Sp, F.Id("B"), F.Sp, F.InMacro, F.Sp,
        Call("List", Domain("N")), F.Comma, F.Sp,
        Hypotheses(), F.Sp, F.Rightarrow, F.Sp, Conclusion()));

    private static Formula Hypotheses() => Par(F.Seq(
        Call("Prime", F.Id("p")),
        F.Sp, F.Land, F.Sp, F.D(2), F.Sp, F.Le, F.Sp, F.Id("a"),
        F.Sp, F.Land, F.Sp, Par(F.Seq(F.Forall, F.Sp, F.Id("b"), F.Sp, F.InMacro, F.Sp, F.Id("B"),
            F.Comma, F.Sp, F.D(2), F.Sp, F.Le, F.Sp, F.Id("b"), F.Sp, F.Land, F.Sp,
            F.Id("p"), F.Sp, F.Mid, F.Sp, F.Id("b"))),
        F.Sp, F.Land, F.Sp, F.Seq(F.Id("a"), F.Caret, F.Grp(F.D(2)), F.Sp, F.Neq, F.Sp, F.D(1),
            F.Sp, F.Pmod, F.Grp(F.Id("p")))));

    private static Formula Conclusion() => F.Seq(
        F.Exists, F.Sp, F.Id("C"), F.Sp, F.InMacro, F.Sp, Domain("R"), F.Comma, F.Sp,
        F.D(0), F.Sp, F.Lt, F.Sp, F.Id("C"), F.Sp, F.Land, F.Sp,
        Par(F.Seq(
            F.Forall, F.Sp, F.Id("c"), F.Sp, F.InMacro, F.Sp, Domain("N"), F.Comma, F.Sp,
            F.Forall, F.Sp, F.Id("L"), F.Sp, F.InMacro, F.Sp, Call("List", Domain("N")), F.Comma, F.Sp,
            Call("Perm", Call("append", F.Id("L"), F.Id("c")), Call("append", F.Id("B"), F.Id("a"))),
            F.Sp, F.Rightarrow, F.Sp,
            F.Forall, F.Sp, F.Id("u"), F.Sp, F.InMacro, F.Sp, Call("V", F.Id("c"), F.Id("L")),
            F.Comma, F.Sp, F.Forall, F.Sp, F.Id("t"), F.Sp, F.InMacro, F.Sp, Domain("R"), F.Comma,
            F.Sp, F.Id("C"), F.Sp, F.Le, F.Sp, new Formula.Norm(
                Call("A", Call("G", F.Id("c"), F.Id("L")), F.Id("u"), F.Id("t"))))));

    private static Formula Domain(string name) => F.Seq(F.Mathbb, F.Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Par(Formula value) => F.Seq(F.Open, value, F.Close);
}
