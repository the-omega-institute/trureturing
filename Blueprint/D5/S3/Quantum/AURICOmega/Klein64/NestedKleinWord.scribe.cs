using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64;

internal sealed class NestedKleinWordDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Klein64/NestedKleinWord.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact rotation, fixed words and reversible cuts of the 60-bit nested word.",
        H("The Nested Klein Word"),
        Blocks(
            Paragraph(Text("Words have width 64. The mask M retains the lowest 60 bits. "
                + "Zoom rotates those bits six places and complements them. "
                + "For a cut at depth n, split returns the high part after shifting and "
                + "the low bits, with cut location six times the natural difference 10 minus n. "
                + "The alternating word repeats five pairs of the seed and its complement, "
                + "starting from the least significant end. An allowed cut is a natural number "
                + "at most ten. The function splitAtAllowedCut restricts split to those cut depths.")),
            Node("rejoin_split", "Rejoining every allowed cut", Join(),
                "Each retained bit is selected from the original high or low part by its position."),
            Node("zoom_ten", "Ten zooms recover the masked word", Ten(),
                "Ten rotations give one full cycle and ten complements cancel."),
            Node("all_iterations_fixed", "Alternating words remain fixed under iteration", Iterates(),
                "The rotated word agrees with the complement at each of the ten slots, including the wrap."),
            Node("fixed_word_iff", "Every fixed word comes from its lowest six bits", Fixed(),
                "The upper four bits are zero at a fixed point. Each higher six-bit slot is "
                + "the complement of its predecessor. Induction from the lowest slot forces the word."),
            Node("split_injective_of_top_bit", "Distinct cuts under a leading bit", DistinctCuts(),
                "If bit 59 is set, the larger cut has that bit at a position beyond all "
                + "retained bits of the smaller cut's high part. Their high parts differ."))));

    private static DocumentBlock.Describe Node(string name, string title, Formula statement, string proof) =>
        Describe.Lean(DescribeId.Create("nested-klein-word-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Module + name), H(title), StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula EqTo(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula All(Formula x, Formula type, Formula body) =>
        Seq(Forall, Sp, Open, x, Sp, Colon, Sp, type, Close, Comma, Sp, body);
    private static Formula ExistsIn(Formula x, Formula type, Formula body) =>
        Seq(Exists, Sp, Open, x, Sp, Colon, Sp, type, Close, Comma, Sp, body);
    private static Formula Word => Call("Word", D(6, 4));
    private static Formula Seed => Call("Word", D(6));
    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula W => F.Id("w");
    private static Formula N => F.Id("n");
    private static Formula A => F.Id("a");

    private static Formula Join() =>
        All(W, Word, All(N, Nat,
            new Formula.Logic(new Formula.Relation(N, FormulaRelationOperator.LessThanOrEqual, D(1, 0)),
                FormulaLogicOperator.Implies,
                EqTo(Call("rejoin", N, Call("split", W, N)), Call("mask", W, F.Id("M"))))));

    private static Formula Iter(Formula count, Formula argument) => Call("zoomIterate", count, argument);

    private static Formula Ten() => All(W, Word,
        EqTo(Iter(D(1, 0), W), Call("mask", W, F.Id("M"))));

    private static Formula Iterates() => All(N, Nat, All(A, Seed,
        EqTo(Iter(N, Call("alternating", A)), Call("alternating", A))));

    private static Formula DistinctCuts() => All(W, Word,
        new Formula.Logic(EqTo(Call("bit", W, D(5, 9)), Call("true")),
            FormulaLogicOperator.Implies,
            Call("Injective", Call("splitAtAllowedCut", W))));

    private static Formula Fixed() => All(W, Word,
        new Formula.Logic(EqTo(Call("zoom", W), W), FormulaLogicOperator.Iff,
            Seq(Open, ExistsIn(A, Seed, EqTo(W, Call("alternating", A))), Close)));
}
