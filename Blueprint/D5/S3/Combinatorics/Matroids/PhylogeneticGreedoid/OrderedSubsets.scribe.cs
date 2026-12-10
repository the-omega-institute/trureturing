using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid;

internal sealed class PhylogeneticOrderedSubsetsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/OrderedSubsets";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/grinbergliber2026phylogenetic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Ordered row and column subsets regroup into child blocks.", "evidence-not-specified-by-formal-manifest"),
        H("Ordered row and column subsets regroup into child blocks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("phylogenetic-orderedsubsets-mem-indexfiber"),
                DeclarationHandle.Create(Module + ".mem_indexFiber"), H("Membership in a child block"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A child-local index belongs to the restricted subset exactly when its global index belongs to the original subset."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-orderedsubsets-mem-orderedimage"),
                DeclarationHandle.Create(Module + ".mem_orderedImage"), H("Membership in an ordered image"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The finite image of an ordered embedding consists precisely of its range."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-orderedsubsets-orderedimage-injective"),
                DeclarationHandle.Create(Module + ".orderedImage_injective"), H("Uniqueness of the ordered enumeration"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Two increasing embeddings with the same finite image coincide."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-orderedsubsets-assemble-apply"),
                DeclarationHandle.Create(Module + ".assemble_apply"), H("Assembled local indices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Under the dependent block equivalence an assembled index is the local embedded index in its corresponding child."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-orderedsubsets-indexfiber-assemble"),
                DeclarationHandle.Create(Module + ".indexFiber_assemble"), H("Recovery of child images"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Restricting the image of an assembled embedding to a child gives exactly the image of that child's embedding."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-orderedsubsets-sum-card-indexfiber"),
                DeclarationHandle.Create(Module + ".sum_card_indexFiber"), H("Partition of the selected indices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The sum of the child intersection sizes equals the cardinality of the original subset."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-orderedsubsets-orderedimage-localorder"),
                DeclarationHandle.Create(Module + ".orderedImage_localOrder"), H("Local increasing enumeration"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The image of the local order embedding is the child intersection."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-orderedsubsets-eq-assemble-of-fibers"),
                DeclarationHandle.Create(Module + ".eq_assemble_of_fibers"), H("Reconstruction from child enumerations"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An ordered embedding equals the assembled child embeddings whenever their images are the respective child intersections."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-orderedsubsets-orderedimage-card"),
                DeclarationHandle.Create(Module + ".orderedImage_card"), H("Image size"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The image of an increasing embedding from a finite initial interval has the size of that interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-orderedsubsets-sum-card-orderedimage"),
                DeclarationHandle.Create(Module + ".sum_card_orderedImage"), H("Total size of the child intersections"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The sum of the sizes of the child intersections of the ordered image is the size of its domain."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-orderedsubsets-indexfiber-card-le"),
                DeclarationHandle.Create(Module + ".indexFiber_card_le"), H("Child intersection capacity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each child intersection has at most the size of its child block."))),
                DescribeRole.Theorem))));
}
