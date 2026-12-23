using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.DecisionTrees;

internal sealed class PermutationQueryOrderDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact two-query recovery of a composition of independent permutations.",
        H("Sharp Order of Two Permutation Queries"),
        Blocks(
            Paragraph(Text("Let I be any type, with no finiteness assumption. The input is an ordered pair of independently varying permutations A and B of I. "
                + "Fix an element x of I. Every key selects one of the two permutations and one input element. A deterministic protocol fixes the first key "
                + "and selects the second key from the first returned value.")),
            Definition("permutation-query-input", "Input", "Input", "The ordered pair of permutations of I."),
            Definition("permutation-query-key", "Key", "Query key", "A Boolean table selector and an element of I. False selects the first permutation and true the second."),
            Definition("permutation-query-answer", "answer", "Single entry answer", "Apply the permutation selected by the Boolean component to the input in the other component."),
            Definition("permutation-query-transcript", "transcript", "Two-answer transcript", "Return the answer to the fixed first key and the answer to the next key selected by that first value."),
            Definition("permutation-query-target", "target", "Composition target", "Apply the first permutation at x and then apply the second permutation to the result."),
            Theorem("permutation-query-exact-order", "exact_order_of_three", "Exact query order on at least three elements",
                "Assume that for each pair u and v of elements there exists an element distinct from both. "
                + "For every x, first key k and second-key function next, the composition target factors through the two-answer transcript "
                + "if and only if k selects the first permutation at x and next(t) selects the second permutation at t for every possible first answer t.",
                "Universal correctness first forces each execution to query both tables. Otherwise a transposition on the unqueried table changes the target "
                + "without changing either answer. With just one queried slot in each table, a point distinct from the missing target slot and the queried slot "
                + "allows the same transposition argument. Thus both keys along the composition must be visited. The first key cannot already name an arbitrary "
                + "first-permutation output, because independently varying that permutation can move x to a different output. The first key must be the "
                + "first permutation at x. All first answers are realized by some permutation, so the second key is forced on the entire answer type. "
                + "Conversely, under the stated order the second returned value is the target."),
            Theorem("permutation-query-two-element", "two_element_reverse", "Sharpness on two elements",
                "Let I be equivalent to the Boolean type. For any x and b, the protocol that first queries the second permutation at b and then "
                + "queries the first permutation at x admits a deterministic decoder of the composition target.",
                "The first answer is B(b) and the second is A(x). If A(x)=b the decoder uses B(b). Otherwise injectivity of B forces its value "
                + "at A(x) to be the other of the two elements. This is a reversed-order protocol with exact recovery on the whole input space."))));

    private static DocumentBlock Definition(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
