using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.CyclicDifferenceSets;

internal sealed class OrderCriterionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/CyclicDifferenceSets/OrderCriterion";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact orders for the four doubling marks.",
        H("Exact orders for the four doubling marks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exact-orders-for-four-doubling-marks"),
                DeclarationHandle.Create(Module + ".affineContains_iff_even_and_eight_le"),
                H("Exact orders for the four doubling marks"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/ArithUnits/alexeevmixon2025forbiddensidon")),
                Blocks(
                    Paragraph(Text("Here R(q) is the residue ring modulo q² + q + 1, Units(R(q)) is its group of units, and Marks(q) is the image of {1, 2, 4, 8} in R(q). Perfect(D) means that each nonzero residue occurs exactly once as an ordered difference of members of D. The assertion concerns each existing perfect difference set in that ring, with q an arbitrary natural number at least two.")),
                    Paragraph(Text("Necessity follows from the doubling counts, including the exclusion at q = 6 modulo 43. For sufficiency at even order q ≥ 8, take the unique translate B closed under doubling. In the one-prime case, if all members were nonunits, they would all be divisible by the same prime and could not represent difference 1. The projection estimates give a unit for supports of sizes two through nine except q = 16, and the product estimate and inclusion–exclusion give a unit at every larger support.")),
                    Paragraph(Text("At q = 16 the modulus is 273 = 3·7·13. A nonunit x outside the multiples of 13 is divisible by 3 or 7. For 3 dividing x, the proof equates x − 2⁹x with 2³x − 2⁶x because their coefficient difference is −5·91. For 7 dividing x, it equates x − 2¹⁰x with 2x − 2⁷x because their coefficient difference is −23·39. In each case reduction modulo 13 shows that the common difference is nonzero and the two ordered pairs have different first entries. Perfection forbids each collision. If every member were a nonunit, all members would be divisible by 13 and difference 1 would be missing.")),
                    Paragraph(Text("With a unit d in B, the residues d, 2d, 4d, and 8d belong to B and multiplication by d⁻¹ gives the desired affine image. The marks are distinct because the modulus is greater than 8.")),
                    Paragraph(Text("The first multiplier theorem gives the existence of a doubling translate at even order, as recorded by Gordon in Theorem 2. The uncentered projection moment is the identity in Baumert–Gordon Theorem 3.1, equation (5).")),
                    Paragraph(Text("Alexeev–Mixon §3 proves the prime-order obstruction and gives an order-eight example. Their Hall–Baer argument in §5 supplies the odd-order obstruction. Will Sawin’s comment under David E. Speyer’s MathOverflow answer 503157 gives eventual existence for classical Singer sets over powers of two. The centered projection estimate and the bounds across all prime support sizes supply the forward implication here. Alexeev–Mixon §8 asks for the minimum size s of a universally forbidden integer Sidon set and for the sets attaining that size. The triple-extension result and the five-point example give 4 ≤ s ≤ 5. The minimum and its classification remain open."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var q = F.Id("q");
        var d = F.Id("D");
        var R = Call("R", q);
        var marks = Call("Marks", q);
        var transform = Seq(F.Id("x"), Sp, Mapsto, Sp, F.Id("u"), Sp, Cdot, Sp,
            F.Id("x"), Sp, Plus, Sp, F.Id("t"));
        var contains = Par(Seq(Bind(Exists, "u", Call("Units", R)), Bind(Exists, "t", R),
            Lvert, Sp, marks, Sp, Rvert, Sp, Eq, Sp, D(4), Sp, Land, Sp,
            marks, Sp, Subseteq, Sp, Call("Image", d, transform)));
        var order = Par(Seq(Call("Even", q), Sp, Land, Sp, D(8), Sp, Le, Sp, q));
        return Disp(Seq(Bind(Forall, "q", Naturals), D(2), Sp, Le, Sp, q, Sp, Rightarrow, Sp,
            Bind(Forall, "D", Call("Finset", R)), Call("Perfect", d), Sp, Rightarrow, Sp,
            Par(Seq(contains, Sp, Leftrightarrow, Sp, order))));
    }

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Bind(Formula quantifier, string name, Formula type) =>
        Seq(quantifier, Sp, F.Id(name), Sp, InMacro, Sp, type, Comma, Sp);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula Par(Formula content) => Seq(Open, content, Close);
}
