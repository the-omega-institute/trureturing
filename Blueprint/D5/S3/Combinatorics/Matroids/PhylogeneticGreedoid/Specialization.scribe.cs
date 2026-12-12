using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid;

internal sealed class PhylogeneticSpecializationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Specialization";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/grinbergliber2026phylogenetic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "One grid specialization preserves all root prefix-minor exponents.", "evidence-not-specified-by-formal-manifest"),
        H("One grid specialization preserves all root prefix-minor exponents"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("phylogenetic-specialization-exists-eval-ne-zero-of-multiaffine"),
                DeclarationHandle.Create(Module + ".exists_eval_ne_zero_of_multiaffine"), H("Simultaneous nonvanishing on a grid"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a finite family of nonzero multiaffine polynomials, grids larger than the family size admit a common nonvanishing evaluation. Their product is nonzero with individual degrees at most the family size. This applies the product-grid lemma in Noga Alon, Combinatorial Nullstellensatz (1999), Lemma 2.1, DOI 10.1017/S0963548398003411, via Mathlib's MvPolynomial.eq_zero_of_eval_zero_at_prod_finset."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-specialization-rootminor-empty"),
                DeclarationHandle.Create(Module + ".rootMinor_empty"), H("Empty prefix minor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The determinant with no rows and no columns is one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-specialization-exponent-empty"),
                DeclarationHandle.Create(Module + ".exponent_empty"), H("Empty normalized score"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The exponent of the empty subset is zero by recursion over child intersections."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-specialization-exists-specialization"),
                DeclarationHandle.Create(Module + ".exists_specialization"), H("One common root specialization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An embedding of a set of size two to the power of the number of selected leaves into the field supplies a grid. There are exactly one fewer nonempty subsets, and every leading polynomial for the corresponding root prefix minor is nonzero and multiaffine. One evaluation keeps all those coefficients nonzero and all lower coefficients zero. The empty minor already equals one."))),
                DescribeRole.Theorem))));
}
