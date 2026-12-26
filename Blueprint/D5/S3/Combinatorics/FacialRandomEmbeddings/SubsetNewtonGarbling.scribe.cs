using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class SubsetNewtonGarblingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Subset Newton garbling", H("Subset Newton garbling"), Blocks(
            Describe.Lean(DescribeId.Create("weighted-garbling-unique"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetNewtonGarbling.weighted_garbling_unique"),
                H("Unique exact labelled subset transport mass"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every weighted subset transport satisfying the exact labelled incidence equations has entries forced by Newton forward differences, not merely those that are permutation invariant. The interval is reduced to an actual finite powerset and the existing Gregory-Newton expansion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-subset-garbling-iff"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetNewtonGarbling.weighted_subset_garbling_iff"),
                H("Complete finite weighted subset transport criterion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The existence of a nonnegative inclusion-supported weighted transport is equivalent to nonnegative forward differences at the common minimum observed size. Actual labelled row sums follow from the zeta weight identity and triangular uniqueness, including zero source rows."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("subset-stochastic-garbling-iff"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetNewtonGarbling.subset_stochastic_garbling_iff"),
                H("Complete real stochastic subset Blackwell criterion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For actual finite labelled masks, an arbitrary real row-stochastic postprocessing satisfies the scaled channel equations exactly if and only if the Newton coefficients of the normalization ratio are nonnegative. The proof derives the inclusion support rather than assuming it and normalizes the forced mass only on positive source rows. Zero rows are given a lawful arbitrary output."))), DescribeRole.Theorem))));
}
