using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Adinkra;

internal sealed class AdinkraPrismGraphDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The prism satisfies the graph conditions of Definition 3 and admits an explicit integral Smith reduction.",
        H("The signed five-color Adinkra prism"),
        Blocks(
            Describe.Lean(DescribeId.Create("connected"),
                DeclarationHandle.Create(Prefix + "connected"),
                H("Connected prism"), StatementSource.FromAuthor(Disp(Formula1())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The endpoint of the specified horizontal route is the chosen first-layer vertex. That route starts at the base vertex and uses at most two horizontal edges. The matching then reaches the second layer."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("adinkra-conditions"),
                DeclarationHandle.Create(Prefix + "isAdinkra"),
                H("Adinkra graph laws"), StatementSource.FromAuthor(Disp(Formula2())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each color acts by a fixed-point-free involution. Two distinct colors commute and trace a square with four distinct vertices, and the product of its signs is negative. The height changes by one along each edge. The bipartition reverses between the two layers."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bicolor-component"),
                DeclarationHandle.Create(Prefix + "bicolor_reachable_iff"),
                H("Bicolor components"), StatementSource.FromAuthor(Disp(Formula3())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The four entries in the alternating walk are closed under both color steps, and each entry is reached along that walk. When the colors are distinct, the entries are pairwise distinct."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dash-count"),
                DeclarationHandle.Create(Prefix + "square_dash_count"),
                H("Dash count on each bicolor square"), StatementSource.FromAuthor(Disp(Formula4())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A dash means a negative sign. The two possible counts are one and three."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("signed-adjacency"),
                DeclarationHandle.Create(Prefix + "C_eq_sum"),
                H("Sum of the color adjacencies"), StatementSource.FromAuthor(Disp(Formula5())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first four color adjacencies sum to the two opposite diagonal blocks. The matching supplies the off-diagonal identities."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("base-adjacency"),
                DeclarationHandle.Create(Prefix + "A_eq_blocks"),
                H("Signed complete bipartite base"), StatementSource.FromAuthor(Disp(Formula6())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The base is indexed by eight vertices via the canonical equivalence from the two parts of size four. The cross block is the binary-indexed sign matrix H."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("integer-laplacian"),
                DeclarationHandle.Create(Prefix + "L_eq"),
                H("Integral signed Laplacian"), StatementSource.FromAuthor(Disp(Formula7())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The degree is five and C is the signed adjacency of the prism."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("integer-smith"),
                DeclarationHandle.Create(Prefix + "integerSmith"),
                H("Integral Smith certificate"), StatementSource.FromAuthor(Disp(Formula8())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Explicit inverse matrices give invertible row and column operations. Multiplication reduces the matrix to the diagonal with eight ones followed by eight twenties."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("polynomial-laplacian"),
                DeclarationHandle.Create(Prefix + "M_eq"),
                H("Weighted Laplacian of the prism"), StatementSource.FromAuthor(Disp(Formula9())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Only the fifth color contributes an indeterminate weight. Applying the polynomial constant map to the integral color matrices preserves their entries."))),
                DescribeRole.Theorem))));

    private static Formula Round(Formula value) => Seq(Open, value, Close);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static Formula Formula1() =>
        new Formula.Logic(Round(Call("Connected", F.Id("graph"))), FormulaLogicOperator.And, Round(Bind(FormulaQuantifier.ForAll, "i", Call("Fin", D(8)), new Formula.Relation(Call("rootRoute", F.Id("i")), FormulaRelationOperator.Equal, Call("inl", F.Id("i"))))));

    private static Formula Formula2() =>
        Call("IsAdinkra", F.Id("graph"), F.Id("step"), F.Id("sign"), F.Id("height"));

    private static Formula Formula3() =>
        Bind(FormulaQuantifier.ForAll, "c", Call("Fin", D(5)), Bind(FormulaQuantifier.ForAll, "d", Call("Fin", D(5)), Bind(FormulaQuantifier.ForAll, "v", F.Id("Vertex"), Bind(FormulaQuantifier.ForAll, "w", F.Id("Vertex"), new Formula.Logic(Round(Call("Reachable", Call("bicolorGraph", F.Id("c"), F.Id("d")), F.Id("v"), F.Id("w"))), FormulaLogicOperator.Iff, Round(Bind(FormulaQuantifier.Exists, "i", Call("Fin", D(4)), new Formula.Relation(Call("square", F.Id("c"), F.Id("d"), F.Id("v"), F.Id("i")), FormulaRelationOperator.Equal, F.Id("w")))))))));

    private static Formula Formula4() =>
        Bind(FormulaQuantifier.ForAll, "c", Call("Fin", D(5)), Bind(FormulaQuantifier.ForAll, "d", Call("Fin", D(5)), Bind(FormulaQuantifier.ForAll, "v", F.Id("Vertex"), new Formula.Logic(Round(new Formula.Relation(F.Id("c"), FormulaRelationOperator.NotEqual, F.Id("d"))), FormulaLogicOperator.Implies, Round(new Formula.Logic(Round(new Formula.Relation(Call("dashCount", F.Id("c"), F.Id("d"), F.Id("v")), FormulaRelationOperator.Equal, D(1))), FormulaLogicOperator.Or, Round(new Formula.Relation(Call("dashCount", F.Id("c"), F.Id("d"), F.Id("v")), FormulaRelationOperator.Equal, D(3)))))))));

    private static Formula Formula5() =>
        new Formula.Relation(F.Id("C"), FormulaRelationOperator.Equal, Call("sumColors", F.Id("colorAdj")));

    private static Formula Formula6() =>
        new Formula.Relation(F.Id("A"), FormulaRelationOperator.Equal, Call("reindex", Call("fromBlocks", D(0), F.Id("H"), Call("transpose", F.Id("H")), D(0))));

    private static Formula Formula7() =>
        new Formula.Relation(F.Id("L"), FormulaRelationOperator.Equal, Seq(Seq(D(5), Sp, Cdot, Sp, F.Id("I")), Sp, Minus, Sp, F.Id("C")));

    private static Formula Formula8() =>
        new Formula.Logic(Round(Call("IsUnit", Call("det", F.Id("U")))), FormulaLogicOperator.And, Round(new Formula.Logic(Round(Call("IsUnit", Call("det", F.Id("V")))), FormulaLogicOperator.And, Round(new Formula.Logic(Round(new Formula.Relation(Seq(Seq(F.Id("U"), Sp, Cdot, Sp, F.Id("L")), Sp, Cdot, Sp, F.Id("V")), FormulaRelationOperator.Equal, Call("diagonal", F.Id("smithFactors")))), FormulaLogicOperator.And, Round(Bind(FormulaQuantifier.ForAll, "i", Call("Fin", D(1, 6)), Bind(FormulaQuantifier.ForAll, "j", Call("Fin", D(1, 6)), new Formula.Logic(Round(Call("le", F.Id("i"), F.Id("j"))), FormulaLogicOperator.Implies, Round(Call("Dvd", Call("smithFactors", Call("vertexOrderInverse", F.Id("i"))), Call("smithFactors", Call("vertexOrderInverse", F.Id("j"))))))))))))));

    private static Formula Formula9() =>
        new Formula.Relation(F.Id("M"), FormulaRelationOperator.Equal, Seq(Seq(Round(Seq(F.Id("X"), Sp, Plus, Sp, D(4))), Sp, Cdot, Sp, F.Id("I")), Sp, Minus, Sp, Seq(Seq(F.Id("X"), Sp, Cdot, Sp, Call("mapC", Call("colorAdj", F.Id("prismColor")))), Sp, Plus, Sp, Call("mapC", Call("sumHorizontal", F.Id("colorAdj"))))));
}
