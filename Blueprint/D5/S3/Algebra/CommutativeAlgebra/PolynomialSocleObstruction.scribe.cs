using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra;

internal sealed class PolynomialSocleObstructionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CommutativeAlgebra/PolynomialSocleObstruction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A simple socle obstructs nonzero coefficient ideals in an unmixed polynomial quotient.",
        H("A local polynomial obstruction from the socle"),
        Blocks(
            Theorem("embedded-prime", "exists_embedded_associatedPrime",
                "An embedded prime from a socle coefficient",
                "Let B be Noetherian, let m be maximal in B, and let J be an ideal of B[X] " +
                "with radical mB[X]. Fix d > 0 and suppose J contains no nonzero polynomial " +
                "of degree below d. Suppose f in J has degree at most d and its degree-d " +
                "coefficient h is nonzero. Assume m annihilates h and every element " +
                "annihilated by m is a B-multiple of h. Then B[X]/J has an associated prime " +
                "strictly containing the radical of J.",
                "For a in m, the polynomial af belongs to J and its degree-d coefficient " +
                "vanishes. The degree bound forces af to be zero. Therefore every coefficient " +
                "of f belongs to the socle and is a multiple of h. Taking the leading " +
                "multiplier to be 1 gives f = Fh for a monic F. The class of h is nonzero " +
                "because d is positive, and its annihilator contains F. An associated prime " +
                "containing that annihilator contains the radical of J and the monic F, " +
                "which lies outside mB[X]."),
            Theorem("local-vanishing", "coefficientIdeal_eq_bot_of_unmixed",
                "Local vanishing of the coefficient ideal",
                "Let B be Artinian local with maximal ideal m, and suppose each nonzero " +
                "element annihilated by m generates the submodule annihilated by m. Let J " +
                "be an ideal of B[X] with radical mB[X] whose quotient has all associated " +
                "primes minimal over J. Fix d > 0. Suppose J contains no nonzero polynomial " +
                "of degree below d. If every h in an ideal H of B occurs as the degree-d " +
                "coefficient of a polynomial of J of degree at most d, then H is zero.",
                "If H is nonzero, take the last nonzero product of a power of m with H. " +
                "The next product is zero because m is nilpotent. A nonzero member of this " +
                "last product belongs to H and is annihilated by m. A lift of that member " +
                "would give an embedded prime by the preceding result."),
            Theorem("global-vanishing", "ideal_eq_bot_of_vanishes_at_minimalPrimes",
                "Vanishing detected at minimal primes",
                "Let B be Noetherian and suppose every associated prime of B as a module " +
                "over itself is minimal. If each member of an ideal H maps to zero in " +
                "every localization of B at a minimal prime, then H is zero.",
                "The annihilator of any nonzero member of H lies in an associated prime P. " +
                "By hypothesis P is minimal. Vanishing in the localization at P would " +
                "give an annihilator element outside P."),
            new DocumentBlock.Section(H("Application to Cummings and Da Silva, Question 2.18"),
                Blocks(Paragraph(Text(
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
                "the radical. The application uses the absence of embedded primes " +
                "transported from the quotient by I and the simple socle of B. The global " +
                "vanishing theorem then uses the unmixedness of N₀ to recover C₀ = N₀.")),
            Paragraph(Text(
                "The source-level proof requires the quotient and localization identities " +
                "for the degree filtration, transport of associated primes, and an " +
                "induction on Definition 2.13 with condition (ii) removed. The induction " +
                "must obtain simple generic socles for the power-ideal cases and transport " +
                "them through the nondegenerate and unit coefficient cases. For that " +
                "transport, each generic component must meet a minimal component of " +
                "the special Rees fiber, and Gorensteinness must lift across the regular " +
                "parameter and descend through the Laurent polynomial extension. The " +
                "equal-radical step uses the local and global vanishing implications above. " +
                "The source is arXiv:2612.22507v1, Definitions 2.7 and 2.13 and Question 2.18.")))))));

    private static DocumentBlock Theorem(string id, string name, string title, string statement,
        string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
