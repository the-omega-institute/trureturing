using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class FivePrimeRelationsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations.";
    private static readonly Formula P = F.Id("p");
    private static readonly Formula Q = Times(D(5), P);
    private static readonly Formula I = F.Id("i");
    private static readonly Formula R = F.Id("r");
    private static readonly Formula S = F.Id("s");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The integer relations at modulus five times a prime have a basis of folded row and column indicators.",
        H("Rows and columns at modulus five times a prime"),
        Blocks(
            Paragraph(Text("Take p prime with p > 5 and let q = 5p. The path indices are the integers from 1 through floor(q/2). A row fixes a positive folded residue modulo p. A column fixes either of the two positive folded residues modulo five. CRT(5, p, a, b) denotes the least nonnegative lift with residues a modulo five and b modulo p.")),
            DescribeAt("five-prime-row-pivot", "rowPivot", "Row pivot",
                All("r", Index(P), Eq(Pivot("rowPivot", R), Fold(Q, Call("CRT", D(5), P, D(0), R)))),
                "Take the CRT residue (0, r) modulo (5, p) and choose its representative modulo simultaneous negation in the lower half.",
                DescribeRole.Definition),
            DescribeAt("five-prime-column-pivot", "columnPivot", "Column pivot",
                All("s", Index(D(5)), Eq(Pivot("columnPivot", S), Fold(Q, Call("CRT", D(5), P, S, D(0))))),
                "Take the CRT residue (s, 0) modulo (5, p) and choose its representative modulo simultaneous negation in the lower half.",
                DescribeRole.Definition),
            DescribeAt("five-prime-private-pivots", "private_pivots", "Private pivots",
                And(
                    All("r", Index(P), All("i", Index(Q), Iff(Eq(I, Pivot("rowPivot", R)),
                        And(Eq(Fold(D(5), I), D(0)), Eq(Fold(P, I), R))))),
                    All("s", Index(D(5)), All("i", Index(Q), Iff(Eq(I, Pivot("columnPivot", S)),
                        And(Eq(Fold(D(5), I), S), Eq(Fold(P, I), D(0))))))),
                "A fixed positive folded residue allows either sign of a nonzero CRT coordinate. If the other CRT coordinate is zero, the two possible lifts differ by simultaneous negation and give one path index."),
            DescribeAt("five-prime-frequency-relations", "sum_frequencies_eq_zero_iff", "Exact integer relations",
                RelationStatement(),
                "Put each integer coefficient at exponents i and q − i in a rational polynomial, with zero at the origin. Its evaluation at the primitive q-th root exp(2πi/q) is the real frequency sum viewed in the complex numbers. Cyclotomic divisibility and the identity Φq(X)(X⁵ − 1)(Xᵖ − 1) = (Xᑫ − 1)(X − 1) give a zero mixed difference for the cyclic coefficients. The shifts by p and five generate their respective CRT axes. Every coefficient therefore equals the sum of its two axis coefficients. Reflection folds each axis, and the origin contributes zero. Conversely the axis-sum form gives zero mixed difference. Evaluation at the primitive root then gives zero because both multipliers are nonzero there. Evaluating at each private pivot recovers its integer weight, which proves independence and uniqueness."),
            DescribeAt("five-prime-block-cardinalities", "block_cardinalities", "Block cardinalities",
                All("r", Index(P), All("s", Index(D(5)),
                    And(Eq(Card(Eq(Fold(P, I), R)), D(5)),
                        And(Eq(Card(Eq(Fold(D(5), I), S)), P),
                            Eq(Card(And(Eq(Fold(P, I), R), Eq(Fold(D(5), I), S))), D(2)))))),
                "The folded-block count gives five indices in a row and p in a column. At an intersection, fix the positive sign of the nonzero row residue. The positive and negative signs of the column residue then give distinct CRT lifts modulo simultaneous negation and exhaust the intersection."))));

    private static DocumentBlock DescribeAt(string id, string declaration, string title, Formula formula,
        string explanation, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(All("p", Seq(Mathbb, Grp(F.Id("N"))),
                Implies(And(Call("Prime", P), new Formula.Relation(D(5), FormulaRelationOperator.LessThan, P)),
                    formula)))), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), role);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
    private static Formula Apply(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);
    private static Formula Index(Formula q) => Call("PathIndex", q);
    private static Formula Fold(Formula h, Formula i) => Call("foldedResidue", h, i);
    private static Formula Pivot(string name, Formula label) => Call(name, P, label);
    private static Formula In(Formula x, Formula a) => Seq(x, Sp, InMacro, Sp, a);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Times(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Plus(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula SumIn(Formula i, Formula domain, Formula term) =>
        Seq(new Formula.Subscript(Sum, In(i, domain)), Sp, term);
    private static Formula Card(Formula condition) =>
        Call("card", Seq(OpenBrace, In(I, Index(Q)), Sp, Mid, Sp, condition, CloseBrace));
    private static Formula IntFunctions(Formula domain) => Seq(domain, Sp, To, Sp, Mathbb, Grp(F.Id("Z")));
    private static Formula Indicator(Formula predicate) =>
        new Formula.Subscript(Seq(Mathbf, Grp(D(1))), predicate);

    private static Formula RelationStatement()
    {
        Formula c = F.Id("c"), w = F.Id("w"), v = F.Id("v");
        Formula parameters = Times(Seq(Open, IntFunctions(Index(P)), Close),
            Seq(Open, IntFunctions(Index(D(5))), Close));
        Formula Representation(Formula pair) => All("i", Index(Q), Eq(Apply(c, I),
            Plus(SumIn(R, Index(P), Times(Apply(new Formula.Subscript(pair, D(1)), R),
                    Indicator(Eq(R, Fold(P, I))))),
                SumIn(S, Index(D(5)), Times(Apply(new Formula.Subscript(pair, D(2)), S),
                    Indicator(Eq(S, Fold(D(5), I))))))));
        Formula unique = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("w"), parameters,
            And(Representation(w), All("v", parameters, Implies(Representation(v), Eq(v, w)))));
        return All("c", IntFunctions(Index(Q)), Iff(
            Eq(SumIn(I, Index(Q), Times(Apply(c, I), Call("frequency", Q, I))), D(0)), unique));
    }
}
