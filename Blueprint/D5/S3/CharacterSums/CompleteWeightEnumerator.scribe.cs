using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.CharacterSums;

internal sealed class CompleteWeightEnumeratorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/CharacterSums/CompleteWeightEnumerator.";
    private static readonly LibraryNoteRef MacWilliams =
        LibraryNoteRef.Create("D5/L/CharacterSums/macwilliams1977completeweights");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The complete weight enumerator and its coefficients can be recovered from the dual code.",
        H("Complete Weight Enumerators and Additive Fourier Transform"),
        Blocks(
            Node("wordComposition", "Word composition", WordComposition(),
                "The exponent at each alphabet symbol is its number of occurrences in the word.",
                DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("wordComposition_apply", "Symbol multiplicity", WordCompositionApply(),
                "The index type I is finite. The summands of the composition are single-symbol vectors.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("dotProductDual", "Dot-product dual", DotProductDual(),
                "Take the orthogonal complement in the word space over the alphabet field, with a finite coordinate set.",
                DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("mem_dotProductDual", "Membership in the dot-product dual", MemDotProductDual(),
                "Every word of the original code pairs to zero with a word of the dual.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("completeWeightEnumerator", "Complete weight enumerator", CompleteWeightEnumerator(),
                "For finite coordinates and a finite alphabet field A, add one monomial in the alphabet variables for each codeword. "
                    + "The coefficient field is K.",
                DescribeRole.Definition, AssessedProvenance.FromRepo(MacWilliams)),
            Node("dualWeightEnumeratorTransform", "Fourier transform over the dual", DualWeightEnumeratorTransform(),
                "The inner sum is the one-coordinate transform. Take its product over coordinates and sum over all dual words.",
                DescribeRole.Definition, AssessedProvenance.FromRepo(MacWilliams)),
            Node("dualWeightEnumeratorTransform_eq", "Complete MacWilliams identity", DualWeightEnumeratorTransformEquality(),
                "A and K are fields and the coordinates and alphabet are finite. "
                    + "The inner character sum is the dual size on the code and zero off the code. "
                    + "Expanding the product and using this orthogonality gives the identity.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(MacWilliams)),
            Node("coeff_dualWeightEnumeratorTransform_div_card", "Fourier coefficient counts codewords", NormalizedCoefficient(),
                "When K has characteristic zero, the dual cardinality is invertible in K. "
                    + "The normalized coefficient is the cardinality of the fiber of the composition map.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(MacWilliams)))));

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
        DescribeId.Create("completeweightenumerator-" + name.Replace('_', '-').ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name),
        H(title), StatementSource.FromAuthor(Disp(formula)), provenance,
        Blocks(Paragraph(Text(prose))), role);

    private static Formula WordComposition()
    {
        var i = F.Id("i");
        var w = F.Id("w");
        return A("I", T, A("A", T, A("w", Arrow(F.Id("I"), F.Id("A")),
        E(C("composition", w), SumAt(InSet(i, F.Id("I")), C("single", C("eval", w, i), D(1)))))));
    }

    private static Formula WordCompositionApply()
    {
        var i = F.Id("i");
        var w = F.Id("w");
        var a = F.Id("a");
        return A("I", T, A("A", T, A("w", Arrow(F.Id("I"), F.Id("A")), A("a", F.Id("A"),
        E(C("multiplicity", w, a), QCard(Bag(Cond(i, E(C("eval", w, i), a)))))))));
    }

    private static Formula DotProductDual()
    {
        var c = F.Id("C");
        return A("I", T, A("A", T, A("C", C("linearCode", F.Id("A"), F.Id("I")),
        E(C("dual", c), C("orthogonal", c, F.Id("dotProduct"))))));
    }

    private static Formula MemDotProductDual()
    {
        var c = F.Id("C");
        var u = F.Id("u");
        var w = F.Id("w");
        var word = Arrow(F.Id("I"), F.Id("A"));
        return A("I", T, A("A", T, A("C", C("linearCode", F.Id("A"), F.Id("I")), A("w", word,
        IfAndOnlyIf(InSet(w, C("dual", c)), A("u", word,
        Impl(InSet(u, c), E(C("dot", u, w), D(0)))))))));
    }

    private static Formula CompleteWeightEnumerator()
    {
        var c = F.Id("C");
        var w = F.Id("w");
        return A("I", T, A("A", T, A("K", T, A("C", C("linearCode", F.Id("A"), F.Id("I")),
        E(C("enumerator", F.Id("K"), c),
        SumAt(InSet(w, c), C("monomial", C("composition", w), D(1))))))));
    }

    private static Formula DualWeightEnumeratorTransform()
    {
        var c = F.Id("C");
        var a = F.Id("a");
        var i = F.Id("i");
        var u = F.Id("u");
        var character = F.Id("psi");
        var kernel = C("eval", character, Mul(C("eval", u, i), a));
        return A("I", T, A("A", T, A("K", T, A("C", C("linearCode", F.Id("A"), F.Id("I")),
        A("psi", C("addChar", F.Id("A"), F.Id("K")), E(C("transform", c, character),
        SumAt(InSet(u, C("dual", c)), ProdAt(InSet(i, F.Id("I")),
        SumAt(InSet(a, F.Id("A")), Mul(kernel, C("variable", a)))))))))));
    }

    private static Formula DualWeightEnumeratorTransformEquality()
    {
        var c = F.Id("C");
        var k = F.Id("K");
        var character = F.Id("psi");
        return A("I", T, A("A", T, A("K", T, A("C", C("linearCode", F.Id("A"), F.Id("I")),
        A("psi", C("addChar", F.Id("A"), k), Impl(NotEq(character, D(1)),
        E(C("transform", c, character),
        Mul(QCard(C("dual", c)), C("enumerator", k, c)))))))));
    }

    private static Formula NormalizedCoefficient()
    {
        var c = F.Id("C");
        var k = F.Id("K");
        var d = F.Id("d");
        var w = F.Id("w");
        var character = F.Id("psi");
        return A("I", T, A("A", T, A("K", T, A("C", C("linearCode", F.Id("A"), F.Id("I")),
        A("psi", C("addChar", F.Id("A"), k), A("d", C("compositionSpace", F.Id("A")),
        Impl(NotEq(character, D(1)), E(
        new Formula.Fraction(C("coeff", C("transform", c, character), d), QCard(C("dual", c))),
        QCard(Bag(Cond(w, Both(InSet(w, c), E(C("composition", w), d)))))))))))));
    }

    private static Formula A(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula C(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula T => F.Id("Type");

    private static Formula E(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.Equal, y);

    private static Formula Arrow(Formula x, Formula y) => Seq(x, Sp, To, Sp, y);

    private static Formula SumAt(Formula index, Formula body) =>
        Seq(Sum, Underscore, Grp(index), Sp, Open, body, Close);

    private static Formula ProdAt(Formula index, Formula body) =>
        Seq(Prod, Underscore, Grp(index), Sp, Open, body, Close);

    private static Formula InSet(Formula x, Formula set) => Seq(x, Sp, InMacro, Sp, set);

    private static Formula Bag(Formula condition) => Seq(OpenBrace, condition, CloseBrace);

    private static Formula Cond(Formula x, Formula condition) => Seq(x, Sp, Mid, Sp, condition);

    private static Formula QCard(Formula x) => C("card", x);

    private static Formula IfAndOnlyIf(Formula x, Formula y) => Seq(x, Sp, Iff, Sp, y);

    private static Formula Impl(Formula x, Formula y) => Seq(x, Sp, Implies, Sp, y);

    private static Formula NotEq(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.NotEqual, y);

    private static Formula Mul(Formula x, Formula y) => Seq(x, Sp, Cdot, Sp, y);

    private static Formula Both(params Formula[] formulas) =>
        Seq(formulas.SelectMany((formula, index) => index == 0
            ? new Formula[] { Open, formula, Close }
            : new Formula[] { Sp, Land, Sp, Open, formula, Close }).ToArray());
}
