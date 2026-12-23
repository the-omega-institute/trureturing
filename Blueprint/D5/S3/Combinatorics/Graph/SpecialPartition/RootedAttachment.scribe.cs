using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpecialPartition;

internal sealed class RootedAttachmentDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Attaching rooted gadgets preserves core and fiber distances",
        H("Rooted attachments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rooted-attachment-vertex"),
                DeclarationHandle.Create(Prefix + "Vertex"),
                H("Attachment vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Vertices are core vertices or pairs of a gadget index and a nonroot vertex of that "
                        + "gadget."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fiber"),
                DeclarationHandle.Create(Prefix + "fiber"),
                H("Gadget fibers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "fiber embeds a gadget and identifies its root with the selected core vertex."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fiber-root"),
                DeclarationHandle.Create(Prefix + "fiber_root"),
                H("Identification at the root"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The root maps to the core vertex selected by the site embedding."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fiber-injective"),
                DeclarationHandle.Create(Prefix + "fiber_injective"),
                H("Injectivity of the fiber map"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Within each gadget, the fiber map is injective."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("core-retract"),
                DeclarationHandle.Create(Prefix + "coreRetract"),
                H("Core retraction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "coreRetract sends an attachment vertex to its core vertex."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("core-retract-fiber"),
                DeclarationHandle.Create(Prefix + "coreRetract_fiber"),
                H("Collapse of a fiber"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The core retraction sends the entire fiber to its selected core vertex."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mem-range-fiber-iff"),
                DeclarationHandle.Create(Prefix + "mem_range_fiber_iff"),
                H("Characterization of the fiber range"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An ambient vertex lies in a fiber exactly when its core retraction is that fiber’s "
                        + "site. Injectivity of the site map distinguishes the fibers."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fiber-retract"),
                DeclarationHandle.Create(Prefix + "fiberRetract"),
                H("Fiber retraction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "fiberRetract retains a vertex in a selected gadget and maps exterior vertices to "
                        + "the selected root."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fiber-retract-fiber"),
                DeclarationHandle.Create(Prefix + "fiberRetract_fiber"),
                H("Retraction on a fiber"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Retracting a vertex embedded in its own fiber recovers the original gadget vertex."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fiber-retract-core"),
                DeclarationHandle.Create(Prefix + "fiberRetract_core"),
                H("Retraction on the core"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every core vertex retracts to the selected gadget’s root."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rooted-attachment-graph"),
                DeclarationHandle.Create(Prefix + "graph"),
                H("Attachment graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The attachment graph contains core edges and the edges of each rooted gadget."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("adj-iff"),
                DeclarationHandle.Create(Prefix + "adj_iff"),
                H("Attachment adjacency"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Adjacency in the attachment graph is exactly core adjacency or adjacency inside one "
                        + "common gadget fiber."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edist-core"),
                DeclarationHandle.Create(Prefix + "edist_core"),
                H("Core distance preservation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Core walks embed in the attachment graph. Retracting ambient walks collapses gadget "
                        + "steps to repetitions and gives the reverse inequality for extended distance."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edist-fiber"),
                DeclarationHandle.Create(Prefix + "edist_fiber"),
                H("Fiber distance preservation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Gadget walks embed in the attachment graph. Retraction onto a single fiber sends "
                        + "exterior vertices to its root and removes collapsed steps, giving the reverse "
                        + "distance bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("lt-edist-outside"),
                DeclarationHandle.Create(Prefix + "lt_edist_outside"),
                H("Shortening outside a fiber"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If a tip has finite extended distance d from its gadget root, every exterior vertex "
                        + "has ambient extended distance strictly greater than d from the tip. Any walk to the "
                        + "exterior has a shorter prefix ending at the root."))),
                DescribeRole.Theorem))));
}
