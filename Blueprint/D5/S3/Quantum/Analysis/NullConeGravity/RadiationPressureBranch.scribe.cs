using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class RadiationPressureBranchDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The timelike radiation Legendre equations have an exact unique inverse throughout their admissible energy and momentum range.",
        H("The timelike radiation pressure branch"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("radiation-pressure-branch"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/RadiationPressureBranch.radiation_pressure_branch"),
                H("Exact image and inverse"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A positive rest-energy variable and a signed velocity of absolute value below one determine the energy and momentum through the two radiation equations. Taking the sum and difference of energy and momentum shows that energy exceeds the absolute momentum.")),
                    Paragraph(Text("Conversely, inside this energy region the larger quadratic root of the energy equation is positive and produces a subluminal signed velocity. Substitution gives both radiation equations. Every admissible pair has a positive linear expression in the rest-energy variable whose square equals the same discriminant. This fixes the larger root and determines the velocity uniquely."))),
                DescribeRole.Theorem)
        ), []));
}
