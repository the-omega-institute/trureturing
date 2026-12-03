using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class RegisteredNormalProbeGramDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One closed-word remainder determines the mixed Gram and signed registered probe readings.",
        H("Mixed Gram of a registered normal return"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("commutator-imaginary-gram"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RegisteredNormalProbeGram.commutator_imaginary_gram"),
                H("Imaginary coordinates determine the commutator Gram"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The real components commute. The imaginary part of a commutator is twice the cross product of the two imaginary vectors.")),
                    Paragraph(Text("The dot product of the two commutators is four times the corresponding difference of products of imaginary dot products."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("registered-normal-probe-gram"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RegisteredNormalProbeGram.registered_normal_probe_gram"),
                H("One guard-square remainder determines every mixed displacement inner product"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The same registered remainder supplies the commutator for each input probe.")),
                    Paragraph(Text("Left and right multiplication scale every mixed inner product by the corresponding squared norms. The guard contributes its fourth power, and the imaginary-coordinate identity evaluates the remaining product.")),
                    Paragraph(Text("A cyclic coordinate analyzer carries the same left and right norm factors. Only the displaced probe carries the squared guard. Each of these three signed readings measures one imaginary coordinate of the common remainder."))),
                DescribeRole.Theorem))));
}
