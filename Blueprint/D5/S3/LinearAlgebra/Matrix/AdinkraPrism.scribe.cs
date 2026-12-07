using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class AdinkraPrismDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/Matrix/AdinkraPrism.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Block elimination computes the prism determinant and the characteristic-two specialization ranks.",
        H("Determinant and ranks of a prism Laplacian"),
        Blocks(
            Describe.Lean(DescribeId.Create("det-prism"),
                DeclarationHandle.Create(Prefix + "det_prism"),
                H("Prism determinant"), StatementSource.FromAuthor(Disp(Formula1())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The opposite signed layers have diagonal blocks (X+q)I−A and (X+q)I+A. The matching blocks are −XI. Eliminate using the scalar matching block. The product of the complementary diagonal blocks depends only on the square of A, and the nonzero power of X cancels from the determinant identity."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("example-det"),
                DeclarationHandle.Create(Prefix + "example_det"),
                H("Determinant of the four-color base prism"), StatementSource.FromAuthor(Disp(Formula2())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The signed complete bipartite base has eight vertices and its adjacency squares to four times the identity."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rank-zero"),
                DeclarationHandle.Create(Prefix + "example_rank_zero"),
                H("Rank after deleting the matching"), StatementSource.FromAuthor(Disp(Formula3())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Modulo two, every nonzero entry of the cross-part block becomes one. The base matrix has rank two and the specialization is its two block-diagonal copies."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rank-one"),
                DeclarationHandle.Create(Prefix + "example_rank_one"),
                H("Rank after restoring the matching"), StatementSource.FromAuthor(Disp(Formula4())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Block row and column operations leave one invertible identity block and one zero block over the field of two elements."))),
                DescribeRole.Theorem))));

    private static Formula Round(Formula value) => Seq(Open, value, Close);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static Formula Formula1() =>
        Bind(FormulaQuantifier.ForAll, "I", F.Id("Type"), Seq(OpenBracket, Call("Fintype", F.Id("I")), CloseBracket, Sp, Seq(OpenBracket, Call("DecidableEq", F.Id("I")), CloseBracket, Sp, Bind(FormulaQuantifier.ForAll, "A", Call("Matrix", F.Id("I"), F.Id("I"), Seq(Mathbb, Grp(F.Id("Z")))), Bind(FormulaQuantifier.ForAll, "q", Seq(Mathbb, Grp(F.Id("Z"))), new Formula.Logic(Round(new Formula.Relation(Seq(F.Id("A"), Sp, Cdot, Sp, F.Id("A")), FormulaRelationOperator.Equal, Seq(F.Id("q"), Sp, Cdot, Sp, Call("identity", F.Id("I"))))), FormulaLogicOperator.Implies, Round(new Formula.Relation(Call("det", Call("prism", F.Id("A"), F.Id("q"))), FormulaRelationOperator.Equal, Seq(Round(Seq(Seq(Call("C", Seq(D(2), Sp, Cdot, Sp, F.Id("q"))), Sp, Cdot, Sp, F.Id("X")), Sp, Plus, Sp, Call("C", Seq(F.Id("q"), Sp, Cdot, Sp, Round(Seq(F.Id("q"), Sp, Minus, Sp, D(1))))))), Caret, Grp(Call("card", F.Id("I"))))))))))));

    private static Formula Formula2() =>
        new Formula.Relation(Call("det", F.Id("exampleMatrix")), FormulaRelationOperator.Equal, Seq(Round(Seq(Seq(Call("C", D(8)), Sp, Cdot, Sp, F.Id("X")), Sp, Plus, Sp, Call("C", D(1, 2)))), Caret, Grp(D(8))));

    private static Formula Formula3() =>
        new Formula.Relation(Call("rank", Call("modTwo", F.Id("exampleMatrix"), D(0))), FormulaRelationOperator.Equal, D(4));

    private static Formula Formula4() =>
        new Formula.Relation(Call("rank", Call("modTwo", F.Id("exampleMatrix"), D(1))), FormulaRelationOperator.Equal, D(8));
}
