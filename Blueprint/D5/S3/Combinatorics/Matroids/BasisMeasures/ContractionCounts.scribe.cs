using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.BasisMeasures;

internal sealed class ContractionCountsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Contraction counts bases containing independent sets and gives the pairwise correlation inequality for balanced matroids.",
        H("Contraction and uniform basis measures"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("matroid-basis-count"),
                DeclarationHandle.Create(Module + ".basisCount"),
                H("Counting bases"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a native matroid M on a type alpha, basisCount M is the Set.ncard "
                    + "of the set of all subsets B of alpha for which M.IsBase B holds. "
                    + "The native ground need not be the whole carrier."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("matroid-containing-basis-count"),
                DeclarationHandle.Create(Module + ".containingCount"),
                H("Prescribing elements of a basis"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every subset S of the same carrier, containingCount M S counts "
                    + "exactly the bases B of M for which S is a subset of B. In particular, "
                    + "the empty prescription counts all bases."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("matroid-minor-count-balance"),
                DeclarationHandle.Create(Module + ".Balanced"),
                H("Balance in every minor"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Balanced M requires the following inequality in every minor N of M, "
                    + "including N equal to M. For any distinct ground elements e and f "
                    + "forming an independent pair, the product of the numbers of bases "
                    + "of N contracted by the pair and of N is at most the product of "
                    + "the numbers of bases of the two singleton contractions."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("matroid-containing-count-contraction"),
                DeclarationHandle.Create(Module + ".containing_count_eq_contraction"),
                H("The contraction bijection"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every matroid M and every independent subset S, containingCount M S "
                    + "equals basisCount of the contraction of M by S. The forward map "
                    + "removes S from an original basis containing S; the inverse adjoins S "
                    + "to a contraction basis. The contraction-base equivalence and "
                    + "disjointness prove that these maps are mutually inverse. "
                    + "Set.ncard transports along this actual bijection without requiring "
                    + "a finite ambient carrier."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("balanced-matroid-pair-correlation"),
                DeclarationHandle.Create(Module + ".balanced_pairwise_negative_correlation"),
                H("Pairwise negative correlation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/MeasureTheory/choe2003rayleigh")),
                Blocks(
                    Paragraph(Text(
                        "For every balanced native matroid M and any distinct ground "
                        + "elements e and f, the number of bases containing both elements "
                        + "times the total number of bases is at most the number containing "
                        + "e times the number containing f. For an independent pair, apply "
                        + "balance to the self minor and use the contraction bijection "
                        + "for the pair and the two singletons. For a dependent pair, "
                        + "no basis contains both elements, so the joint count is zero.")),
                    Paragraph(Text(
                        "For a finite carrier, dividing by the square of the positive "
                        + "total basis count gives the pairwise negative correlation "
                        + "inequality in the uniform basis distribution. Loops, parallel "
                        + "elements, empty or proper grounds and rank zero are included. "
                        + "The integer inequality itself is stated on arbitrary carriers, "
                        + "with the usual Set.ncard convention on infinite sets; no "
                        + "uniform probability distribution is asserted in that setting.")),
                    Paragraph(Text(
                        "The cited source introduces the minor-count balance condition on "
                        + "its first printed page and places basis measures in a finite "
                        + "probability space on printed page eight. This is the pairwise "
                        + "counting consequence of the classical negative association theorem. "
                        + "The formalization proves this counting implication, rather than "
                        + "the full negative association assertion for arbitrary events."))),
                DescribeRole.Theorem))));
}
