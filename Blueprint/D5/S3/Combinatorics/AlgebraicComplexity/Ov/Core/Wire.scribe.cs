using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Ov.Core;

internal sealed class WireDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The values of a spectral point at wires", H("The values of a spectral point at wires"),
        Blocks(
            Paragraph(Text("The parts of Lemma lem:exponents (`Paper/Tensors.lean`) in the form in which the development cites them, and what follows at once for tensors whose legs are moved.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Ov/Core/Wire.pull_e"),
                H("pull_e"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The distances of a pull-back.")))))));
}
