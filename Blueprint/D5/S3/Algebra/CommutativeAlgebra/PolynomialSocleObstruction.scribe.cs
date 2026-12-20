using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra;

internal sealed class PolynomialSocleObstructionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CommutativeAlgebra/PolynomialSocleObstruction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A simple socle obstructs nonzero coefficient ideals in an unmixed polynomial quotient.",
        H("A local polynomial obstruction from the socle"),
        Blocks(
            Theorem("associated-prime", "exists_associatedPrime_gt_map_C",
                "An associated prime above the extended ideal",
                "Let B be a Noetherian commutative ring, let m be an ideal of B, and let J " +
                "be an ideal of B[X]. Fix d > 0 and suppose J contains no nonzero polynomial " +
                "of degree below d. Suppose f in J has degree at most d and its degree-d " +
                "coefficient h is nonzero. Assume m annihilates h and every element " +
                "annihilated by m is a B-multiple of h. Then B[X]/J has an associated prime " +
                "strictly containing the extension mB[X].",
                "For a in m, the polynomial af belongs to J and its degree-d coefficient " +
                "vanishes. The degree bound and the absence of nonzero lower-degree elements " +
                "force af to be zero. Thus every coefficient of f is annihilated by m. " +
                "The single-generator hypothesis makes every such coefficient a multiple " +
                "of the same h. Taking the degree-d multiplier to be 1 gives f = Fh for " +
                "a monic F. The constant polynomial h has degree zero, so d > 0 and the " +
                "absence of nonzero lower-degree elements ensure that its class survives " +
                "in the quotient. Its annihilator contains F and mB[X]. Since 1 in m " +
                "would annihilate the nonzero h, the monic F lies outside mB[X]. An " +
                "associated prime containing the annihilator therefore strictly contains mB[X]."),
            Theorem("local-vanishing", "coefficientIdeal_eq_bot_of_unmixed",
                "Local vanishing of the coefficient ideal",
                "Let B be an Artinian local commutative ring with maximal ideal m, and suppose each nonzero " +
                "element annihilated by m generates the submodule annihilated by m. Let J " +
                "be an ideal of B[X] with radical mB[X] whose quotient has all associated " +
                "primes minimal over J. Fix d > 0. Suppose J contains no nonzero polynomial " +
                "of degree below d. If every h in an ideal H of B occurs as the degree-d " +
                "coefficient of a polynomial of J of degree at most d, then H is zero.",
                "If H is nonzero, take the last nonzero product of a power of m with H. " +
                "The next product is zero because m is nilpotent. A nonzero member of this " +
                "last product belongs to H and is annihilated by m. Its lift gives an " +
                "associated prime strictly above mB[X]. Here mB[X] is the radical of J " +
                "and is prime, so the associated prime is embedded. This contradicts the " +
                "minimality hypothesis."),
            new DocumentBlock.Section(H("Local step for Cummings and Da Silva, Question 2.18"),
                Blocks(Paragraph(Text(
                "Example 2.17(c) illustrates the role of the single-generator hypothesis. " +
                "Over the field K, pass to B = K[x,z]/(z⁴,xz²,x²) using the three degree-zero " +
                "generators of I. In B[y] the remaining generator is xy + z². The monomial " +
                "basis gives the same annihilator (x,z²) for x and z². In any nonzero " +
                "multiple of xy + z², the highest multiplier coefficient outside that " +
                "annihilator therefore gives a nonzero term of positive degree. Multiplying " +
                "by z gives the degree-one lift (xz)y + z³. Both xz and z³ are annihilated " +
                "by (x,z), and they are linearly independent over K by the monomial basis " +
                "of B. Every B-multiple of xz is a K-multiple of xz. Thus z³ cannot be " +
                "factored through the leading coefficient xz. This calculation is on paper. " +
                "The Lean checks cover the two local theorems above.")),
            Paragraph(Text(
                "Write the polynomial ring as S[y], and write C₀ and N₀ for the " +
                "contractions of the two coefficient ideals to S. The degree-zero " +
                "Gröbner generators give N₀S[y] contained in I. Set A = S/N₀, " +
                "H = C₀/N₀, and J = I/N₀S[y] inside A[y]. The degree initial ideal " +
                "to establish after quotient and localization is yᵈ times the extended " +
                "coefficient ideal. Its degree components supply the lower-degree " +
                "vanishing and degree-d lifts in the local theorem.")),
            Paragraph(Text(
                "At a minimal prime of A, put B equal to the localization and m equal " +
                "to its maximal ideal. Equality of the coefficient radicals puts the " +
                "image of H inside m. To verify the radical of the localized J, suppose " +
                "a member has a coefficient outside m. Split it after its highest such " +
                "coefficient into a polynomial with unit leading coefficient and a tail " +
                "with all coefficients in m. The tail is nilpotent. A power of the first " +
                "polynomial then belongs to J and still has unit leading coefficient, " +
                "contrary to the initial ideal. Nilpotence of m also puts mB[y] inside " +
                "the radical. Given the transported absence of embedded primes and a " +
                "simple socle of B, the local theorem forces the image ideal of H to be zero. " +
                "To recover C₀ = N₀ from vanishing at every minimal prime, the source-level " +
                "argument uses the unmixedness of N₀. In that case each nonzero element of H " +
                "survives at a minimal prime of A containing its annihilator.")),
            Paragraph(Text(
                "The source-level coefficient and localization step remains open in Lean. It requires the " +
                "quotient and localization identities for the degree filtration and the " +
                "transport of the associated-prime hypotheses.")),
            Paragraph(Text(
                "The generic simple-socle and recursive steps also remain open. An induction on Definition 2.13 " +
                "with condition (ii) removed " +
                "must obtain simple generic socles for the power-ideal cases and transport " +
                "them through the nondegenerate and unit coefficient cases. For that " +
                "transport, each generic component must meet a minimal component of " +
                "the special Rees fiber, and Gorensteinness must lift across the regular " +
                "parameter and descend through the Laurent polynomial extension. " +
                "See arXiv:2612.22507v1, Definitions 2.7 and 2.13, Example 2.17(c), " +
                "and Question 2.18.")))))));

    private static DocumentBlock Theorem(string id, string name, string title, string statement,
        string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
