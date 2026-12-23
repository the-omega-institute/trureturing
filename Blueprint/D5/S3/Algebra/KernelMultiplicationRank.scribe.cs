using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class KernelMultiplicationRankDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/KernelMultiplicationRank.";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/Algebra/leoreanu2026kernelmultiplication");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The kernel multiplication property at all localizations of a torsion-free module over a domain is determined by its fraction-field rank.",
        H("Kernel multiplication and fraction-field rank"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("km-definition"),
                DeclarationHandle.Create(Owner + "IsKM"),
                H("Kernel multiplication"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Definition 2.1 requires that every R-linear endomorphism f of M have kernel equal to I times M for some ideal I of R. The ideal multiple is the submodule I acting on the top submodule."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("km-zero-injective"),
                DeclarationHandle.Create(Owner + "isKM_of_zero_or_injective"),
                H("Zero and injective endomorphisms"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If each endomorphism is zero or injective, its kernel is the full module or the zero submodule. The unit ideal and zero ideal give the corresponding ideal multiples. Proposition 4.6 (pp. 4–5) uses this principle to prove KM and Rickart sufficiency for nonzero torsion-free rank-one modules over integral domains."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("km-all-localizations-rank"),
                DeclarationHandle.Create(Owner + "all_localizations_km_iff_fraction_rank"),
                H("Criterion for every localization"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let R be an integral domain and M a torsion-free R-module. All module localizations at multiplicative sets avoiding zero are KM over their respective localized rings if and only if the dimension over the fraction field of R of the full fraction localization of M is at most one. The dimension is cardinal rank, allowing arbitrary dimension and including the zero module.")),
                    Paragraph(Text("For necessity, the full fraction localization is a vector space. The proof adapts Corollary 5.6 directly: if a basis has distinct indices, projection onto one basis vector has nonzero proper kernel. A nonzero endomorphism of a torsion-free KM module must be injective, since a nonzero ideal element acting on a vector with nonzero image would contradict torsion-freeness.")),
                    Paragraph(Text("For sufficiency, localization preserves cardinal rank and torsion-freeness. Proposition 4.6 gives the nonzero rank-one case by extending endomorphisms to the fraction field, and rank zero gives the zero module. The Lean proof uses a direct independent-pair argument covering rank at most one. A vector with nonzero image and a nonzero vector in the kernel would be linearly independent, since applying the endomorphism to a linear dependence forces the first coefficient to vanish and torsion-freeness then forces the second coefficient to vanish. Rank at most one excludes such a pair.")),
                    Paragraph(Text("Combining the rank-one sufficiency of Proposition 4.6, the zero-module case, preservation under localization, and the field criterion of Corollary 5.6 yields the all-localizations equivalence for the torsion-free domain subclass of Section 11, Problem 1. Modules with torsion and rings with zero divisors require other analysis."))),
                DescribeRole.Theorem)
        ), []));
}
