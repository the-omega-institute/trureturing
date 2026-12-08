using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class SharpCutoffMediatorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single omitted Laurent cosine mode contributes to the sharp cutoff pairing.",
        H("The omitted cosine pair at a sharp cutoff"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sharp-cutoff-mediator"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/SharpCutoffMediator.sharp_cutoff_mediator"),
                H("The omitted mediator overlap for two ordered tests"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Represent a cosine as one half the sum of the positive and negative Laurent monomials. Use their constant coefficient to form the triple-cosine overlap, with the Euler derivatives on the two varying modes and an overall minus sign for the spatial derivative overlap.")),
                    Paragraph(Text("Let i and j be positive natural test frequencies with i less than j and j at most the cutoff R. Use R for the retained position frequency and R plus i minus j for the retained momentum frequency.")),
                    Paragraph(Text("Sum the position–momentum overlap minus its reverse over discarded positive frequencies above R and at most twice R. Add the mass coefficient to the product of the gradient coefficient, R, and the sum of R and i. Multiply this sum by the kinetic coefficient and divide by sixteen."))),
                DescribeRole.Theorem)
        ), []));
}
