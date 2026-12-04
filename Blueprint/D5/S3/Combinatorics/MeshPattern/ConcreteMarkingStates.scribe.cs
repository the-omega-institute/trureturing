using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MeshPattern;

internal sealed class ConcreteMarkingStatesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/MeshPattern/ConcreteMarkingStates.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/gaokitaevlili2026separablemesh");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Concrete marking states for separable mesh patterns.",
        H("Concrete marking states for separable mesh patterns"),
        Blocks(
            Paragraph(Text("There are 1041 formal states. Degree zero contributes one state. Degree one contributes 2 to the fourth power from its four cells. Degree two contributes two orders, each with 2 to the ninth power from its nine cells.")),
            Node("gao-2-concretemarkingstates", "Degrees, order and occupied cells", "transition_exact",
                "When two states carry a total of at most two marks, their transition yields a state with the summed degree, the joined order and the translated union of occupied cells for the chosen sign."),
            Paragraph(Text("For either sign and any two states, mapping degree over the optional transition returns their total degree when it is at most two. A larger total gives no transition. This follows from the degree of the state in the exact transition and the degree guard in the transition definition.")),
            Node("gao-3-concretemarkingstates", "Transition realizes joined markings", "transition_join",
                "For both signs and any pair of nonempty permutations, the state of joined admissible markings is exactly the transition of the states of the two child markings.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
