using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MeshPattern;

internal sealed class MeshD006D016D020Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/MeshPattern/MeshD006D016D020.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/galehenbekgaokitaevlilizhanseitov2026mesh132");

    public DocumentDefinition Create()
    {
        var n = F.Id("n");
        var p = F.Id("p");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var av = Call("Av132", n);
        var count = All("inc", F.Id("Bool"), All("mask", nat,
            All("word", Call("List", nat), Eq(Call("occ", F.Id("inc"), F.Id("mask"), F.Id("word")),
                Call("literalPairCount", F.Id("inc"), F.Id("mask"), F.Id("word"))))));
        var transport = All("n", nat, All("p", av,
            And(Transport("d006", D(1, 7, 4), D(3, 0), n, p),
                And(Transport("d016", D(4, 6), D(2, 6, 1), n, p), Transport("d020", D(2, 5, 4), D(9, 5), n, p)))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Explicit occurrence-preserving bijections for the D006, D016 and D020 pairs on 132-avoiders.",
            H("Three mesh-pattern bijections on 132-avoiding permutations"),
            Blocks(
                Describe.Lean(DescribeId.Create("three-pair-literal-count"),
                    DeclarationHandle.Create(Prefix + "occ"), H("Literal mesh occurrences"),
                    StatementSource.FromAuthor(Disp(count)), AssessedProvenance.FromLiterature(Source),
                    Blocks(Paragraph(Text("The literal pair count ranges over positions i < j with the required value order. Each unselected entry has column equal to the number of selected positions to its left, and row equal to the number of selected values below it. A pair contributes one exactly when every unselected entry lies in a cell whose bit 3 times the column plus the row is zero. The Boolean inc selects order 12 when true and order 21 when false."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("d006-mesh-map"),
                    DeclarationHandle.Create(Prefix + "d006"), H("D006 with reflection"),
                    StatementSource.FromAuthor(Disp(MapType("d006", n, nat, av))),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(Paragraph(Text("Use the ranked binary tree owned by MeshD004, which splits a word at each maximum. For a nonempty tree, reflect the root's left subtree. Insert a node at the end of the right subtree's left spine and attach the reflection as the new node's right child. The empty tree stays empty. The inverse cuts that spine node and restores a root with the reflected detached subtree on the left and the remainder on the right."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("d016-mesh-map"),
                    DeclarationHandle.Create(Prefix + "d016"), H("D016 by left-spine insertion"),
                    StatementSource.FromAuthor(Disp(MapType("d016", n, nat, av))),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(Paragraph(Text("Use the same insertion and cut with the identity on the detached subtree. Insertion preserves the total number of nodes, and the rank encoding gives a permutation of the same size avoiding 132. In both constructions the cut returns the attached subtree and original remainder, and reinsertion recovers the cut input."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("d020-mesh-map"),
                    DeclarationHandle.Create(Prefix + "d020"), H("D020 by a two-element exchange"),
                    StatementSource.FromAuthor(Disp(MapType("d020", n, nat, av))),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(Paragraph(Text("For n at least two, exchange the increasing permutation and the permutation obtained by reversing its first two entries. Fix all other permutations. On trees, remove successive terminal maxima until the two-node base. Exchange its two shapes and restore the removed maxima. A branch that lacks the required terminal maxima is fixed. At sizes zero and one the map is the identity."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("three-pair-count-transport"),
                    DeclarationHandle.Create(Prefix + "result"), H("Occurrence-count transport"),
                    StatementSource.FromAuthor(Disp(transport)), AssessedProvenance.FromRepo(Source),
                    Blocks(
                        Paragraph(Text("The theorem settles the D006, D016 and D020 instances of Question 2 in Section 6. The pairs are (12;30) with (21;174), (12;261) with (21;46), and (12;95) with (21;254). Each map is an equivalence of Av132(n) for every natural n, so both inverse laws hold and both maps take values in the same ranked avoidance class. Applying the corresponding equality to the inverse image gives the reverse count identity.")),
                        Paragraph(Text("The exact position split has five placements. A pair lies wholly on the left or right, uses the maximum with a left or right entry, or spans both blocks. Right pairs are blocked by the maximum at (0,2). A spanning pair descends, so it fails the increasing patterns' order test. For each decreasing mask, the maximum blocks the pair in shaded cell (1,2). For a left pair the root is in (2,2) and the right entries are in (2,0). Thus mask 261 blocks every left pair, and masks 95 and 254 let a left pair survive exactly when the right block is empty.")),
                        Paragraph(Text("For a pair using the maximum, the mask tests reduce to terminal-maximum, left-to-right-minimum, separator and singleton conditions. A separator is both a left-to-right minimum and a right-to-left maximum. The descending recurrences for masks 174 and 46 reduce along the inserted left spine to the separator count and the left-to-right-minimum count of the attached subtree, respectively. Reflection identifies the separator count with the mask-30 count plus the terminal-maximum indicator.")),
                        Paragraph(Text("For masks 95 and 254 the singleton contributions are supported on the two distinct size-two trees. Above that size the count is zero when the maximum is not terminal and otherwise is inherited from the left subtree. This gives one occurrence on the corresponding distinguished word and zero elsewhere. Both counts vanish at sizes zero and one."))),
                    DescribeRole.Theorem)),
            []));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula And(Formula left, Formula right) =>
        Seq(Open, left, Sp, Land, Sp, right, Close);

    private static Formula MapType(string name, Formula n, Formula nat, Formula av) =>
        All("n", nat, Seq(Call(name, n), Sp, Colon, Sp, Call("Equiv", av, av)));

    private static Formula Transport(string map, Formula decreasing, Formula increasing, Formula n, Formula p) =>
        Eq(Call("occ", F.Id("false"), decreasing, Call("val", Call(map, n, p))),
            Call("occ", F.Id("true"), increasing, Call("val", p)));
}
