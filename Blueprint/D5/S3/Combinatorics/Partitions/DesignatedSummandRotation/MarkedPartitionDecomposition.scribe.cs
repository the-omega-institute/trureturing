using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.DesignatedSummandRotation;

internal sealed class MarkedPartitionDecompositionDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/MarkedPartitionDecomposition";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Fourier/yaqubi2026designatedsummands");
    private static readonly Formula Naturals = F.Seq(F.Mathbb, F.Grp(F.Id("N")));
    private static readonly Formula Integers = F.Seq(F.Mathbb, F.Grp(F.Id("Z")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Three Young diagrams, a runner index and distinct multiples of three.",
            "external-open-problem-resolution"),
        H("Decomposing a partition with designated summands"),
        Blocks(
            Paragraph(Text("A marked partition chooses one actual row in each block of equal positive row lengths. "
                + "Lean uses a zero-based Fin index in each block. Yaqubi and Mirzavaziri describe the row marking "
                + "and count ordered tuples of prescribed total size in section 2 and Definition 2.1. "
                + "<https://arxiv.org/pdf/2611.05623v2#page=2>")),
            Paragraph(Text("The decomposition supplies the single-component coordinates for Problem 6.5. "
                + "The problem asks for a statistic on ordered marked tuples of total size 3n + 2, with k at least 4 "
                + "and congruent to 1 modulo 3, whose three residue classes have equal size. The authors prefer "
                + "an explicit bijection on Young diagrams. Yaqubi–Mirzavaziri, arXiv:2611.05623v2, section 6, "
                + "page 20, Problem 6.5. <https://arxiv.org/pdf/2611.05623v2#page=20>")),

            Definition("coreWeight", "Packed runner weight",
                Blocks(Paragraph(Text("For natural N and a, the function computes the weight at padding 4N + 2 "
                    + "with runner index a. The notation int casts a natural number to an integer. "
                    + "The subtraction, squaring and final arithmetic take place in the integers."))),
                CoreWeight()),
            Definition("Decomposition", "The five decomposition coordinates",
                Blocks(Paragraph(Text("For each natural N, Decomposition(N) has an index a in Fin((4N + 2) + 1), "
                    + "three ordered Young diagrams named first, second and third, and a multiset of natural "
                    + "numbers called residual. The natural value of a and its natural complement in 4N + 2 "
                    + "are each at least N. Every residual part is positive and divisible by three, and no part "
                    + "is repeated. The integer cast of N equals twice the sum of the three integer-cast diagram "
                    + "cell counts, plus coreWeight at N and the natural value of a, plus the integer cast of the "
                    + "sum of the residual parts.")))),
            Definition("markedPartitionEquivDecomposition", "The single-partition equivalence",
                Blocks(
                    Paragraph(Text("For every natural N, the equivalence starts with the multiplicity split in "
                        + "the proof of Hao's Lemma 3.1. At each present size d, keep all copies in the ordinary "
                        + "partition if the first copy is marked. Otherwise, take as many copies as the one-based "
                        + "mark position and keep the rest in the ordinary partition. Pack the selected copies "
                        + "into parts of size 2d, reserving three copies for a single part of size 3d when the "
                        + "selected count is odd. Hao's ordinary-partition step in (3.1) uses a 2-core and two "
                        + "2-quotients. Robert X. J. Hao, arXiv:2103.02135v1, Lemma 3.1, pages 7–8. "
                        + "<https://arxiv.org/pdf/2103.02135v1#page=7>")),
                    Paragraph(Text("In the fixed-padding realization, pad the ordinary diagram to 4N + 2 rows "
                        + "and take a to be the size of the even beta-set runner. Decode the even and odd runners "
                        + "at their own lengths to obtain the first and second diagrams. Halve each even part "
                        + "from the multiplicity split to obtain the third diagram and retain the distinct "
                        + "multiples of three as the residual. The inverse encodes and merges the first two "
                        + "runners at the recorded lengths, doubles the third diagram's row lengths and undoes "
                        + "the multiplicity split. At each recovered positive multiplicity, the mark is the "
                        + "first occurrence if zero copies were packed, and otherwise the occurrence whose "
                        + "one-based position equals the packed count."))),
                Equivalence()))));

    private static DocumentBlock Definition(string name, string title, BlockSequence content, Formula? formula = null) =>
        Describe.Lean(
            DescribeId.Create("marked-partition-decomposition-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + name), H(title),
            formula is null ? StatementSource.WithoutFormula() : StatementSource.FromAuthor(F.Disp(formula)),
            AssessedProvenance.FromRepo(Source), content, DescribeRole.Definition);

    private static Formula CoreWeight()
    {
        var n = F.Id("N");
        var a = F.Id("a");
        var center = Add(Multiply(F.D(2), n), F.D(1));
        var imbalance = F.Seq(F.Open, Subtract(Call("int", a), Call("int", center)), F.Close);
        var value = F.Seq(F.Open, Call("coreWeight", n, a), F.Colon, F.Sp, Integers, F.Close);
        return AllNaturals("N", AllNaturals("a",
            Equal(value, Subtract(Multiply(F.D(2), new Formula.Power(imbalance, F.D(2))), imbalance))));
    }

    private static Formula Equivalence()
    {
        var n = F.Id("N");
        return AllNaturals("N", F.Seq(Call("markedPartitionEquivDecomposition", n), F.Colon, F.Sp,
            Call("Equiv", Call("MarkedPartition", n), Call("Decomposition", n))));
    }

    private static Formula AllNaturals(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), Naturals, body);
}
