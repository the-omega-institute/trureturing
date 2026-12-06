using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class PosteriorVariationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The most informative environmental readout for the uniform eight-path half-pinching model.",
        H("How far can an environmental record move a path posterior?"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("eight-path-half-pinching-posterior-variation"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/PosteriorVariation.result"),
                H("Largest attainable average posterior total variation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Give each of eight paths probability 1/8. Its normalized environmental record has entry 5 on that path and 1 elsewhere, divided by √32. Distinct records have inner product 1/2. A finite complex POVM on this record has mean posterior total variation at most 841/1280, with each outcome weighted by its Born probability. Outcomes of probability zero contribute zero.")),
                    Paragraph(Text("Wallden, Dunjko and Andersson (arXiv:1312.5205) give general minimum-cost quantum measurement conditions. Here each subset is a decision label with its own reward. For each outcome select the paths whose posterior exceeds 1/8. A single dual matrix bounds the advantage of every subset. Its eigenvalues on the uniform vector and its orthogonal complement are 5/16 and 11/10. Equality is attained by a POVM with eight singleton effects and twenty-eight pair effects. The kernel checks positivity, resolution of the identity, and the Born probabilities of that measurement.")),
                    Paragraph(Text("The operational quantity is inference from a fully accessible environment at fixed overlap. Interpreting a posterior change as transported physical mass requires a separate source model and space-time calibration. The finite causal-coupling theorem takes both probability measures as inputs. It addresses a different step in that interpretation."))),
                DescribeRole.Theorem)
        ), []));
}
