using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.DesignatedSummandRotation;

internal sealed class YaqubiMirzavaziriThreeCycleDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/YaqubiMirzavaziriThreeCycle.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Fourier/yaqubi2026designatedsummands");

    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Residues = Call("ZMod", D(3));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A column rotation gives three equally sized statistic fibers on ordered marked tuples.",
        H("Yaqubi–Mirzavaziri Problem 6.5"),
        Blocks(
            Paragraph(Text("MarkedTuple(k,N) consists of ordered k-tuples of partitions whose sizes sum to N, "
                + "with one actual row marked in each block of equal rows in each component. Empty components "
                + "are allowed. [Yaqubi–Mirzavaziri, arXiv:2611.05623v2, §2 and Definition 2.1]"
                + "(https://arxiv.org/pdf/2611.05623v2#page=2)")),
            Describe.Lean(
                DescribeId.Create("yaqubi-mirzavaziri-three-cycle-rotate"),
                DeclarationHandle.Create(Owner + "rotate"),
                H("Rotation of marked tuples"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For all natural j and N, rotate is a permutation of MarkedTuple(3j + 1,N). "
                        + "Group the first 3j components in consecutive triples in their original order. "
                        + "Apply markedPartitionEquivDecomposition to the last component. The split gives three "
                        + "Young diagrams of weight twice their cell counts, a staircase encoded by the runner "
                        + "index, and distinct positive parts divisible by three. "
                        + "[Hao, arXiv:2103.02135v1, Lemma 3.1, pp. 7–8]"
                        + "(https://arxiv.org/pdf/2103.02135v1#page=7)")),
                    Paragraph(Text("The fixed data are the last component's size, the runner index, and the "
                        + "distinct parts. Subtract the staircase size and the sum of those parts from N to "
                        + "obtain the mobile weight W. Rotate each triple and the three auxiliary diagrams "
                        + "right by the least representative of W modulo three, including zero. One right "
                        + "turn sends positions 2, 0, 1 into positions 0, 1, 2 respectively. This preserves "
                        + "both W and the total auxiliary weight. Reassemble the last component by the "
                        + "inverse split and restore the original tuple indexing. The inverse uses the same "
                        + "number of left turns."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("yaqubi-mirzavaziri-three-cycle-statistic"),
                DeclarationHandle.Create(Owner + "statistic"),
                H("Natural column-weight statistic"),
                StatementSource.FromAuthor(Disp(StatisticStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each zero-based column b, W_b(x) sums the sizes at position b "
                    + "of the marked triples and twice the cell count of auxiliary diagram b from the same "
                    + "split. The statistic uses these natural weights before rotation."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("yaqubi-mirzavaziri-three-cycle-result"),
                DeclarationHandle.Create(Owner + "result"),
                H("Cube law, unit shift, and equal residue fibers"),
                StatementSource.FromAuthor(Disp(ResultStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For natural j and n, let T be MarkedTuple(3j + 1,3n + 2). The three "
                        + "clauses hold together, including at j = 0. Here card is Fintype.card of the "
                        + "indicated subtype, and the casts and addition in the shift are in ZMod 3. "
                        + "The case j ≥ 1 is the paper's range k ≡ 1 modulo three with k ≥ 4. Problem 6.5 "
                        + "asks for a statistic with three equal residue classes and prefers an explicit "
                        + "bijection on Young diagrams. "
                        + "[Yaqubi–Mirzavaziri, arXiv:2611.05623v2, §6, p. 20, Problem 6.5]"
                        + "(https://arxiv.org/pdf/2611.05623v2#page=20)")),
                    Paragraph(Text("Three applications return every triple to its initial position because the "
                        + "turn count stays fixed. One right turn adds W to the statistic modulo three. "
                        + "The staircase size is zero or one modulo three, and each fixed part is a multiple "
                        + "of three. At size 3n + 2 the mobile residue w is therefore nonzero, so w turns "
                        + "add w² = 1 in ZMod 3. The rotation restricts to a bijection from each residue fiber "
                        + "to the next."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("yaqubi-mirzavaziri-designated-triplet-statistic"),
                    ResolutionKind.Proved)))));

    private static Formula StatisticStatement()
    {
        var x = F.Id("x");
        var components = Add(Seq(D(3), F.Id("j")), D(1));
        var tuples = Call("MarkedTuple", components, F.Id("N"));
        var value = Ascribed(Call("statistic", x), Naturals);
        var weightOne = new Formula.Apply(new Formula.Subscript(F.Id("W"), D(1)), [x]);
        var weightTwo = new Formula.Apply(new Formula.Subscript(F.Id("W"), D(2)), [x]);
        return All("j", Naturals, All("N", Naturals,
            All("x", tuples, Equal(value, Add(weightOne, Multiply(D(2), weightTwo))))));
    }

    private static Formula ResultStatement()
    {
        var tuples = F.Id("T");
        var x = F.Id("x");
        var rotated = Call("rotate", x);
        var cube = All("x", tuples, Equal(Call("rotate", Call("rotate", rotated)), x));
        var shift = All("x", tuples,
            Equal(StatisticResidue(rotated), Add(StatisticResidue(x), D(1))));
        var fibers = All("a", Residues, All("b", Residues,
            Equal(FiberCard(tuples, F.Id("a")), FiberCard(tuples, F.Id("b")))));
        return new Formula.Aligned([
            Seq(Amp, Forall, Sp, F.Id("j"), Comma, Sp, F.Id("n"), Colon, Sp, Naturals, Comma),
            Seq(Amp, Open, cube, Close, Sp, Land),
            Seq(Amp, Open, shift, Close, Sp, Land),
            Seq(Amp, fibers)]);
    }

    private static Formula FiberCard(Formula tuples, Formula residue) =>
        Call("card", Seq(OpenBrace, F.Id("x"), Colon, Sp, tuples, Sp, Mid, Sp,
            Equal(StatisticResidue(F.Id("x")), residue), CloseBrace));

    private static Formula StatisticResidue(Formula tuple) => Ascribed(Call("statistic", tuple), Residues);

    private static Formula Ascribed(Formula value, Formula type) => Seq(Open, value, Colon, Sp, type, Close);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
}
