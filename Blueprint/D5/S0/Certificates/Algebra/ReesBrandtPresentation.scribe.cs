using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Algebra;

internal sealed class ReesBrandtPresentationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S0/Certificates/Algebra/ReesBrandtPresentation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/ayik1999reesgenerators");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite presentations transfer between a Brandt monoid on finitely many blocks and its label group.",
        H("Ordinary presentations of Brandt monoids"),
        Blocks(
            Node("monoid-presentation", "Finite ordinary presentation", "MonoidFinitePresentation",
                DescribeRole.Definition, "A finite alphabet and finitely many equations between free "
                + "monoid words present the monoid when the generated congruence gives it up to "
                + "multiplicative equivalence. The empty word represents the global identity."),
            Node("invariance", "Invariance under isomorphism", "congr", DescribeRole.Theorem,
                "A multiplicative equivalence transports the presentation to the other monoid."),
            Node("generation", "A finite alphabet generates", "isMulFG", DescribeRole.Theorem,
                "Every finite ordinary presentation provides a finite generating set."),
            Node("singleton", "An empty alphabet presents a singleton", "of_subsingleton", DescribeRole.Theorem,
                "The empty alphabet and no equations present every singleton monoid."),
            Node("label", "The label readout", "value", DescribeRole.Definition,
                "The readout takes the group label of an arrow and the group identity at "
                + "zero and at the separate global unit."),
            Node("unit-label", "The label of the identity", "value_one", DescribeRole.Theorem,
                "The monoid identity reads as the group identity in either block convention."),
            Node("product-label", "The label of a nonzero product", "value_mul", DescribeRole.Theorem,
                "When a product is nonzero, its label is the product of the two labels."),
            Node("matched-edges", "Product of matched arrows", "edge_mul_edge", DescribeRole.Theorem,
                "Matched arrows multiply their group labels and keep the outside endpoints."),
            Node("brandt-presentation", "Finite presentation and the local group", "presentation_iff",
                DescribeRole.Theorem, "On any nonempty finite block type, the Brandt monoid has "
                + "a finite ordinary presentation exactly when its label group has a finite "
                + "group presentation. Signed local generators, block connectors and the "
                + "absorbing zero present the Brandt monoid. The local identity remains distinct "
                + "from the empty word in the multiple-block case. Conversely, only relations "
                + "with nonzero value are needed to compare words evaluating to the same "
                + "nonzero element. Projecting those relations to labels and expressing each "
                + "signed letter by a word in the base block gives a finite group presentation. "
                + "This is the Brandt case of the finiteness theory of Ayik and Ruskuc."))));

    private static DocumentBlock Node(string id, string title, string name, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
