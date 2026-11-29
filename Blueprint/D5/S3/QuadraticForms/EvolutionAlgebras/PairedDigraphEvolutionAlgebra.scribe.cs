using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class PairedDigraphEvolutionAlgebraDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra";
    private const string Digest =
        "A paired digraph gives a simple perfect m-ary evolution algebra with an explicit field-valued automorphism group.";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    private static Formula Apply(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Op(string name, params Formula[] args) =>
        Apply(Seq(Operatorname, Grp(F.Id(name))), args);
    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Sup(Formula value, Formula exponent) => Seq(Grp(value), Caret, Grp(exponent));
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula And(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Imp(Formula premise, Formula body) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, body);
    private static Formula Compose(Formula left, Formula right) => Seq(left, Sp, Circ, Sp, right);

    private static DocumentBlock DescribeStatement(string declaration, string title, Formula formula, string explanation,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Survey),
            Blocks(Paragraph(DefinitionDsl.Text(explanation))), role);

    public DocumentDefinition Create()
    {
        var k = F.Id("K");
        var m = F.Id("m");
        var v = F.Id("v");
        var w = F.Id("w");
        var i = F.Id("i");
        var j = F.Id("j");
        var x = F.Id("x");
        var b = F.Id("b");
        var c = F.Id("c");
        var f = F.Id("f");
        var a = F.Id("a");
        var p = F.Id("p");
        var index = F.Id("I");
        var vertices = F.Id("V");
        var slots = Op("Fin", m);
        var tagged = Op("Tag", vertices);
        var product = Sub(Mu, m);
        var tuple = F.Id("t");
        var space = Sup(k, tagged);
        var e = F.Id("e");
        var z = F.Id("z");
        var s = F.Id("s");
        var scalarGroup = Op("RootsOfUnity", Subtract(m, D(1)), k);
        var graphGroup = Op("Aut", Gamma);
        var groups = Seq(scalarGroup, Sp, Times, Sp, graphGroup);
        var positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, m);
        var atLeastTwo = new Formula.Relation(D(2), FormulaRelationOperator.LessThanOrEqual, m);
        var paired = Op("pair", s);
        var actual = Apply(e, z, s);
        var inverse = Sup(paired, Seq(Minus, D(1)));

        var monomial = Some("p", Op("Perm", index), Some("a", new Formula.TypeArrow(index, k),
            All("i", index, And(NotEqual(Apply(a, i), D(0)),
                Equal(Apply(f, Apply(b, i)), Multiply(Apply(a, i), Apply(b, Apply(p, i))))))));
        var leftProduct = Equal(Apply(product, Op("const", Sub(e, v))),
            Add(Add(Sub(e, v), Sub(f, v)), Seq(Sub(Sum, Seq(v, Sp, To, Sp, w)), Sp, Sub(e, w))));
        var equivalent = Seq(e, Colon, Sp, groups, Sp, Sim, Sp, Sub(Op("Aut", product), k));
        var coordinateAction = All("z", scalarGroup, All("s", graphGroup, All("x", space, All("j", tagged,
            Equal(Apply(actual, x, j), Multiply(z, Apply(x, Apply(inverse, j))))))));
        var basisAction = All("z", scalarGroup, All("s", graphGroup, All("i", tagged,
            Equal(Apply(actual, Sub(b, i)), Multiply(z, Sub(b, Apply(paired, i)))))));

        return DocumentDefinition.Create(ScribeNode.Create(Digest, H("The paired digraph m-ary evolution algebra"),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "Let K be a field and Γ a finite directed relation on V. Tag(V) is the disjoint union of two copies "
                    + "of V. The carrier is the space of K-valued functions on Tag(V). Its coordinate basis b has "
                    + "vectors eᵥ and fᵥ on the first and second copies. The arity m gives the slot type Fin(m).")),
                DescribeStatement("graphProduct", "Multiplication on the paired coordinate space",
                    Seq(product, Colon, Sp, Sup(space, m), Sp, To, Sp, space),
                    "The map is the sum over basis coordinates i of the product of the m input coordinates at i "
                    + "times the prescribed constant basis product at i. These output vectors are obtained by "
                    + "transporting the coordinate basis along (x, y) ↦ ((I + N)x + y, x), where N sums "
                    + "incoming coordinates along arrows. The inverse sends (u, v) to (v, u − (I + N)v).",
                    DescribeRole.Definition),
                DescribeStatement("graphProduct_e", "The first copy",
                    Imp(positive, All("v", vertices, leftProduct)),
                    "For m > 0, const(eᵥ) is the input tuple with eᵥ in every slot. The sum uses the out-neighbors of v."),
                DescribeStatement("graphProduct_f", "The second copy",
                    Imp(positive, All("v", vertices, Equal(Apply(product, Op("const", Sub(f, v))), Sub(e, v)))),
                    "For m > 0, the constant tuple of fᵥ multiplies to its partner eᵥ."),
                DescribeStatement("graphProduct_mixed", "Mixed basis products vanish",
                    All("t", new Formula.TypeArrow(slots, tagged),
                        Imp(Some("j", slots, Some("k", slots, NotEqual(Apply(tuple, j), Apply(tuple, F.Id("k"))))),
                            Equal(Apply(product, Compose(b, tuple)), D(0)))),
                    "Every coordinate has a zero input factor whenever two basis labels differ."),
                Paragraph(DefinitionDsl.Text(
                    "The product is symmetric in its input slots. At each basis coordinate i, a slot permutation "
                    + "reindexes the finite product of the input coordinates at i over Fin(m). Commutativity in K "
                    + "makes the product independent of that permutation, so every coefficient in the sum is preserved.")),
                DescribeStatement("perfect", "Products span the carrier",
                    Imp(positive, Equal(Op("span", k, Op("range", product)), space)),
                    "For m > 0, each transported basis vector occurs as a constant basis product."),
                DescribeStatement("monomial", "Monomiality over every field",
                    Imp(And(atLeastTwo, And(Op("LinearIndependent", k, c),
                        Seq(f, Sp, InMacro, Sp, Op("Aut", Op("diagonal", b, c, m))))),
                        monomial),
                    "Here I is any finite basis index set, b is a basis of any K-vector space, and m ≥ 2. "
                    + "The diagonal product has constant products c and zero mixed products. Its automorphisms "
                    + "are linear equivalences preserving the entire multilinear map. A row with two nonzero "
                    + "entries would give a mixed tuple whose image product has a nonzero coefficient of an "
                    + "independent constant product. Invertibility supplies every row and column with a nonzero "
                    + "entry. The permutation p sends each input index to its output index."),
                DescribeStatement("simple", "Simplicity under directed connectivity",
                    Op("IsSimple", product),
                    "Assume m ≥ 2 and Γ is nonempty, loopless and strongly connected. An ideal absorbs any "
                    + "product with an input in the ideal. Inserting one nonzero ideal element and filling the "
                    + "other slots with a basis vector isolates a nonzero multiple of a constant basis product. "
                    + "The partner edges and directed paths force all constant products into the ideal, which "
                    + "then equals the carrier. The product span is nonzero."),
                DescribeStatement("automorphismMulEquiv", "The full field-valued group and its actual action",
                    new Formula.Aligned([equivalent, coordinateAction, basisAction]),
                    "Assume m ≥ 2 and Γ is nonempty, loopless and strongly connected. The isomorphism e takes "
                    + "a scalar root z with z^(m−1) = 1 and a directed graph permutation s. The paired permutation applies s "
                    + "to both tagged copies. The two action equations hold for every root, graph permutation, "
                    + "vector x and appropriate basis or coordinate index. A monomial automorphism preserves "
                    + "the support of the constant products. The added loops identify the first copy, and "
                    + "the matching forces the same permutation on the second copy. The loop equations give "
                    + "a^m = a at each first-copy scale. The matching and directed paths make all scales common. "
                    + "The displayed actions give all automorphisms and determine both factors uniquely.",
                    DescribeRole.Definition),
                Paragraph(DefinitionDsl.Text(
                    "This answers the field-valued classification for the paired construction in Survey Question 43's "
                    + "second interrogative. The functor over arbitrary commutative K-algebras, including nonreduced "
                    + "algebras, and the corresponding universality question remain open here.")))));
    }
}
