using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Dynamics;

internal sealed class AffineSensitiveSupportDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Observer/Dynamics/AffineSensitiveSupport.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sensitive coordinates determine behavior under coordinatewise affine actions and classify stable readout kernels for families containing those actions.",
        H("Sensitive coordinates under affine actions"),
        Blocks(
            Describe.Lean(DescribeId.Create("affine-action-word"),
                DeclarationHandle.Create(Owner + "action_word_iff"), H("A one-action witness for each sensitive difference"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a finite coordinate set over any field and an arbitrary readout of the full product. A coordinate is sensitive if changing that coordinate alone can change the readout. Coordinatewise affine actions include constant updates. Two states agree on the sensitive coordinates exactly when their readouts agree after every single action, or equivalently after every finite action word.")),
                    Paragraph(Text("If the states differ at a sensitive coordinate, interpolate their two entries to a pair that witnesses sensitivity and use constants elsewhere. If the states agree on the sensitive coordinates, each action preserves that agreement and the readout depends only on those coordinates."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("affine-stable-projection"),
                DeclarationHandle.Create(Owner + "stable_iff"), H("Stable readout kernels are coordinate projections"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On a finite coordinate set over a field, let a family of transformations contain all the coordinatewise affine actions. Equality of readout is preserved by every member exactly when the readout is an injective relabeling of the sensitive projection and every member preserves the fibers of that projection. In particular this applies to transformation monoids.")),
                    Paragraph(Text("Stability under the affine actions forces states with equal readouts to agree on their sensitive coordinates. Finiteness gives the reverse implication by connecting states through finitely many changes outside the sensitive coordinates. Each change leaves the readout fixed. Extending an assignment of the sensitive coordinates by zero elsewhere defines the relabeling. The coordinate projection has all such assignments in its image."))),
                DescribeRole.Theorem)),
        []));
}
