using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CompleteGraphProducts;

internal sealed class ArbitraryCorePrimeDivisorDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/CompleteGraphProducts/ArbitraryCorePrimeDivisor";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reciprocal coprimality gives a return floor after a prime-divisible extension.",
        H("Prime-divisible extensions of a finite core"),
        Blocks(
            Paragraph(Text("A shifted order is the order of a complete graph minus one. Let E be the finite core and B the list of "
                + "additional shifted orders. Write P(E) for the monic shifted integral return numerator and Rev(P(E)) for "
                + "its coefficient reversal. Red(p,Q) reduces the coefficients of Q in the field with p elements. "
                + "Append concatenates lists, and Perm allows all permutations, including repeated shifted orders. "
                + "G(a,L) is the direct product represented by the list L with the singleton [a] appended, with "
                + "vertex type V(a,L). The function A gives the diagonal adjacency return amplitude.")),
            Describe.Lean(
                DescribeId.Create("product-floor-of-coprime-core"),
                DeclarationHandle.Create(Module + ".productGraph_floor_of_coprime_core"),
                H("A common positive return floor from coprimality of the core"),
                StatementSource.FromAuthor(CoreStatement()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(
                    Paragraph(Text("When E and B are both empty, no list ending in [a] permutes their concatenation. "
                        + "Any positive bound then satisfies the same implication.")),
                    Paragraph(Text("At a shifted order b divisible by p, the numerator recurrence reduces to substitution "
                        + "of X^b for X. Monicity and the degree bound for the other term give the same substitution for "
                        + "the reciprocal. Applying each substitution to a Bézout identity transports coprimality from "
                        + "the core to the entire list with B in front.")),
                    Paragraph(Text("Reciprocal coprimality excludes zeros of the integral numerator on the unit circle. "
                        + "Evaluation at exp(it) shows that the normalized return spectrum is nonzero at each real time. "
                        + "Its continuous modulus has a positive minimum over one period. The spectral identity at every "
                        + "vertex and permutation invariance of the spectrum give the same minimum for every factor ordering."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("two-triangles-prime-extension-floor"),
                DeclarationHandle.Create(Module + ".two_triangles_prime_extension_floor"),
                H("Two triangle factors and a prime-divisible extension"),
                StatementSource.FromAuthor(TrianglesStatement()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(
                    Paragraph(Text("Two triangles have shifted orders [2,2]. The numerator is X²(X³ + 2)² and its "
                        + "reciprocal is (1 + 2X³)². The reciprocal factor 1 + 2X³ is coprime to X by its constant term. "
                        + "Subtracting twice X³ + 2 from 1 + 2X³ leaves −3, which is invertible for every prime other "
                        + "than three. Coprimality survives the powers and product, so the arbitrary-core theorem "
                        + "applies to every extension in the statement, including in characteristic two.")),
                    Paragraph(Text("In characteristic three, X = 1 is a common root of the two reduced polynomials. "
                        + "This prime therefore lies outside the coprimality criterion. For p = 5, the shifted orders "
                        + "[2,2,5,5,5] satisfy the two-triangle criterion. Each prime divides at most three of these "
                        + "five shifted orders."))),
                DescribeRole.Theorem))));

    private static Formula CoreStatement() => F.Disp(F.Seq(
        PrimeDomain(), F.Forall, F.Sp, F.Id("E"), F.Comma, F.Id("B"), F.Sp, F.InMacro, F.Sp, ListDomain(),
        F.Comma, F.Sp, Par(F.Seq(
            Call("Prime", F.Id("p")), F.Sp, F.Land, F.Sp,
            Orders(F.Id("E")), F.Sp, F.Land, F.Sp, Orders(F.Id("B")), F.Sp, F.Land, F.Sp,
            DivisibleExtension(), F.Sp, F.Land, F.Sp,
            Call("IsCoprime", Call("Red", F.Id("p"), Call("P", F.Id("E"))),
                Call("Red", F.Id("p"), Call("Rev", Call("P", F.Id("E"))))))),
        F.Sp, F.Rightarrow, F.Sp, Floor(F.Id("E"))));

    private static Formula TrianglesStatement() => F.Disp(F.Seq(
        PrimeDomain(), F.Forall, F.Sp, F.Id("B"), F.Sp, F.InMacro, F.Sp, ListDomain(), F.Comma, F.Sp,
        Par(F.Seq(Call("Prime", F.Id("p")), F.Sp, F.Land, F.Sp,
            Orders(F.Id("B")), F.Sp, F.Land, F.Sp, DivisibleExtension(),
            F.Sp, F.Land, F.Sp, F.Id("p"), F.Sp, F.Neq, F.Sp, F.D(3))),
        F.Sp, F.Rightarrow, F.Sp, Floor(F.Seq(F.OpenBracket, F.D(2), F.Comma, F.D(2), F.CloseBracket))));

    private static Formula PrimeDomain() => F.Seq(
        F.Forall, F.Sp, F.Id("p"), F.Sp, F.InMacro, F.Sp, Domain("N"), F.Comma, F.Sp);

    private static Formula Orders(Formula list) => OverOrders(list, F.Seq(
        F.D(2), F.Sp, F.Le, F.Sp, F.Id("b")));

    private static Formula DivisibleExtension() => OverOrders(F.Id("B"), F.Seq(
        F.Id("p"), F.Sp, F.Mid, F.Sp, F.Id("b")));

    private static Formula OverOrders(Formula list, Formula predicate) => Par(F.Seq(
        F.Forall, F.Sp, F.Id("b"), F.Sp, F.InMacro, F.Sp, list, F.Comma, F.Sp, predicate));

    private static Formula Floor(Formula core) => F.Seq(
        F.Exists, F.Sp, F.Id("C"), F.Sp, F.InMacro, F.Sp, Domain("R"), F.Comma, F.Sp,
        F.D(0), F.Sp, F.Lt, F.Sp, F.Id("C"), F.Sp, F.Land, F.Sp, Par(F.Seq(
            F.Forall, F.Sp, F.Id("a"), F.Sp, F.InMacro, F.Sp, Domain("N"), F.Comma, F.Sp,
            F.Forall, F.Sp, F.Id("L"), F.Sp, F.InMacro, F.Sp, ListDomain(), F.Comma, F.Sp,
            Call("Perm", Call("Append", F.Id("L"), F.Seq(F.OpenBracket, F.Id("a"), F.CloseBracket)),
                Call("Append", core, F.Id("B"))),
            F.Sp, F.Rightarrow, F.Sp, F.Forall, F.Sp, F.Id("u"), F.Sp, F.InMacro, F.Sp,
            Call("V", F.Id("a"), F.Id("L")), F.Comma, F.Sp,
            F.Forall, F.Sp, F.Id("t"), F.Sp, F.InMacro, F.Sp, Domain("R"), F.Comma, F.Sp,
            F.Id("C"), F.Sp, F.Le, F.Sp,
            new Formula.Norm(Call("A", Call("G", F.Id("a"), F.Id("L")), F.Id("u"), F.Id("t"))))));

    private static Formula ListDomain() => Call("List", Domain("N"));
    private static Formula Domain(string name) => F.Seq(F.Mathbb, F.Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Par(Formula value) => F.Seq(F.Open, value, F.Close);
}
