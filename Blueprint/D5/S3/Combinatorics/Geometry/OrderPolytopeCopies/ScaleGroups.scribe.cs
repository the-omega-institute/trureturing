using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.OrderPolytopeCopies;

internal sealed class ScaleGroupsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Descent/mou2026homotheticbarcodes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Grouping real copies by scale.",
        H("Grouping real copies by scale"),
        Blocks(
            Describe.Lean(DescribeId.Create("copyunion-subset-iff"),
                DeclarationHandle.Create(Module + ".copyUnion_subset_iff"),
                H("Containment of a union of copies"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A real host contains the union of a family exactly when it contains each member copy."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("equal-scale-normalization"),
                DeclarationHandle.Create(Module + ".equal_scale_normalization"),
                H("Cancellation of a common positive scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a finite family at a common positive scale, dividing real translations by that scale produces as many distinct translations as there are copies. The sum of the translation set with the template vertex set has the same cardinality as the original union."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mem-fittingcopies"),
                DeclarationHandle.Create(Module + ".mem_fittingCopies"),
                H("All fitting parameter pairs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A parameter pair is counted exactly when its copy lies in the host. The family is finite since a copy's translation and the image of a fixed nonzero template vertex are an ordered pair of host points and determine both parameters."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cross-scale-union-bound"),
                DeclarationHandle.Create(Module + ".cross_scale_union_bound"),
                H("Loss from intersecting scale groups"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For two families with unequal scales across the two groups, the sum of their union sizes exceeds the total union size by at most the product of the family sizes."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("threshold-of-single-scale"),
                DeclarationHandle.Create(Module + ".threshold_of_single_scale"),
                H("From one scale to arbitrary scales"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Assume that each set of at most seven real translations satisfies the one-scale bound. Any family of at most seven distinct positive parameter pairs then has a union of at least the threshold size. Separate one scale, use the cross-scale intersection bound, and induct on the remaining family. The threshold values satisfy the resulting binary split inequalities."))),
                DescribeRole.Theorem))));
}
