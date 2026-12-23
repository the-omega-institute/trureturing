using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class KernelMultiplicationLocalizationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/KernelMultiplicationLocalization.";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/Algebra/leoreanu2026kernelmultiplication");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The mixed-prime integer module is KM, while localization at powers of thirty produces a free plane which fails KM.",
        H("A localization obstruction for kernel multiplication modules"),
        Blocks(
            Definition("km-denominator-ring", "denomRing", "Rational denominator ring",
                "D(a) is the subring of rational numbers whose reduced denominator divides a power of the natural number a. For positive a this is the integer ring with a inverted."),
            Definition("km-mixed-module", "mixedModule", "Mixed-prime module",
                "The integer submodule M of the rational plane consists of (x,y) with x in D(10), y in D(15), and x−y in D(6)."),
            Theorem("km-scalar", "mixedModule_scalar", "Scalar rigidity",
                "Each integer-linear endomorphism acts on every vector of M by one rational scalar.",
                "A rational number divisible in D(a) by every power of a prime coprime to a must vanish, because cross multiplication and coprimality force its reduced numerator to be divisible by arbitrarily large prime powers. All two-power divisions of (1,0), three-power divisions of (0,1), and five-power divisions of (1,1) belong to M. Linearity and these divisibilities force the matrix of images of the integer basis to be scalar. Clearing the denominators of any vector by a power of thirty extends this scalar formula to the whole module."),
            Theorem("km-source", "mixedModule_km", "The original module is KM",
                "M satisfies Definition 2.1 over the integers.",
                "Multiplication by a nonzero rational scalar is injective on the rational plane. A zero scalar yields the zero map. In each case the kernel is an ideal multiple of M."),
            Theorem("km-not-finite", "mixedModule_not_finite", "Unbounded denominators",
                "M is not finitely generated over the integers.",
                "A finite generating set would admit one common power of thirty clearing its first coordinates. The same power would then clear every first coordinate by integer linearity. Arbitrary two-power divisions of the first basis vector contradict that uniform bound."),
            Theorem("km-ring-localization", "denomRing_thirty_localization", "The localized scalar ring",
                "D(30) satisfies the Mathlib ring localization predicate at powers of the integer thirty.",
                "Each power of thirty is invertible in D(30), every element clears to an integer by such a power, and the integer inclusion is injective."),
            Definition("km-localization-map", "localizationMap", "Coordinate inclusion",
                "The integer-linear map sends each coordinate of M to the same rational number in D(30)."),
            Theorem("km-module-localization", "mixedModule_isLocalized", "The localized module",
                "The coordinate inclusion satisfies the Mathlib IsLocalizedModule predicate at powers of thirty.",
                "The denominators act by bijective scalar multiplication. A common power of thirty sends any pair in D(30) squared into the integer lattice contained in M. The inclusion identifies no distinct elements."),
            Theorem("km-projection-obstruction", "localized_not_km", "The projection obstruction",
                "The square of D(30) fails the KM condition over D(30).",
                "For projection onto the first coordinate, every ideal element acting on (1,0) would have to vanish if the kernel were the corresponding ideal multiple. Thus that ideal is zero, but (0,1) is a nonzero member of the kernel."),
            Theorem("km-counterexample", "km_localization_counterexample", "Failure of unconditional localization ascent",
                "M is KM and is not finitely generated. Its localization at powers of thirty is free of rank two over D(30) and fails KM.",
                "The scalar rigidity, denominator bound, localization predicates and projection obstruction establish all assertions. This resolves the failure of unconditional ascent in Section 11, Problem 1, and complements the torsion-free domain rank criterion.")
        ), []));

    private static DocumentBlock Definition(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
