using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.TraceClass;

internal sealed class LocalizedCrossGramDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Trace-norm convergence and finite-subset error for matched output slices.",
        H("Countable localized mixed Gram sums"),
        Blocks(Describe.Lean(
            DescribeId.Create("countable-localized-cross-gram"),
            DeclarationHandle.Create("D5/S3/Quantum/Analysis/TraceClass/LocalizedCrossGram.hasSum_localized_cross_gram"),
            H("Strong output resolution and trace-norm tails"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let R and S be bounded endomorphisms of a complete complex Hilbert space, and let Q_j be self-adjoint idempotents whose unconditional sum acts as the identity on every vector. In a common Hilbert basis, write c_j for the product of the Hilbert–Schmidt norms of Q_j R and Q_j S. Assume both localized factors are Hilbert–Schmidt on each slice and that the c_j are summable. The theorem bundles the matched products (Q_j R)* (Q_j S) as trace-class operators, proves their unconditional trace-norm sum is R* S, and bounds the trace-norm error at each finite subset F by the sum of c_j over its complement. The empty subset gives a bound for the whole product.")),
                Paragraph(Text("The classical two-factor Schatten inequality bounds each local product. Completeness gives a limit of the series in the trace norm. Passing to pointwise evaluation is continuous by operator-norm domination. The identity (Q_j R)* (Q_j S) = R* Q_j S then identifies the pointwise sum with R* S by the strong resolution. Pairwise orthogonality is used in the Book to establish that resolution for the disjoint slices. The Lean theorem takes the strong resolution as an input.")),
                Paragraph(Text("In the physical proof of Appendix H, use the residual R and the corresponding model crossing S = C̃₊ or C̃₋ and let Q_j act by multiplication by the indicator of [j,j+1) on the exterior output chart. The paper proves summability of the localized residual norms and a uniform bound on the localized model norms, so their products are summable. The same paper step applies to the other mixed term by taking the adjoint. The kernel estimates and the physical width comparison are outside this Lean statement. [Book consumer](https://github.com/the-omega-institute/trureturing-books/issues/9957) · [Formalization scope](https://github.com/the-omega-institute/trureturing/issues/43389).")),
                Paragraph(Text("The paper reduction for R,S : H → K extends each to the off-diagonal corner of H ⊕ K that sends (x,y) to (0,Rx) or (0,Sx). Extend the output resolution by the identity on H at one slice, or add the projection onto H as one extra slice with zero localized factors. The products are then the original products on H, extended by zero on K. The trace norms and localized Hilbert–Schmidt norms agree by the orthonormal basis formed from the two summands. This corner reduction is a paper argument.")),
                Paragraph(Text("A paper example on ℓ²(ℕ) uses coordinate projections and diagonal R and S. Give R the entry 1 on even indices and 2^(−j−1) on odd indices, and interchange the assignments for S. Each factor has infinitely many entries equal to 1 and is outside the global Hilbert–Schmidt class. The product of the two local norms at j is 2^(−j−1), with total 1.")),
                Paragraph(Text("The classical global product estimate is credited as a prerequisite. [Melrose, Hilbert–Schmidt, trace and Schatten ideals](https://math.mit.edu/~rbm/18.102Sp20/Chapter3.pdf) · [Bell, trace class and Hilbert–Schmidt operators, Theorem 18](https://jordanbell.info/LaTeX/mathematics/traceclass/)."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula h = F.Id("H"), index = F.Id("I"), r = F.Id("R"), s = F.Id("S"), q = F.Id("Q");
        Formula l = F.Id("L"), c = F.Id("c"), j = F.Id("j"), f = F.Id("F"), x = F.Id("x");
        Formula b = F.Id("b"), ht = F.Id("hT");
        Formula op = Call("BoundedComplexOperator", h);
        Formula trace = Call("TraceClass", h);
        Formula qr = Mul(Call("Q", j), r), qs = Mul(Call("Q", j), s);
        Formula product = Mul(Call("adjoint", r), s), term = Mul(Call("adjoint", qr), qs);
        Formula target = Call("ofOperator", product, ht);
        Formula localBound = Mul(Call("HSNorm", b, qr), Call("HSNorm", b, qs));
        Formula equality = new Formula.Relation(Call("underlying", Call("L", j)),
            FormulaRelationOperator.Equal, term);
        Formula tail = new Formula.Relation(new Formula.Norm(new Formula.Binary(target,
                FormulaBinaryOperator.Subtract, Call("finiteSum", l, f))),
            FormulaRelationOperator.LessThanOrEqual, Call("omittedSum", c, f));
        Formula conclusion = Bind(FormulaQuantifier.Exists, "L", Call("Family", index, trace),
            And(Bind(FormulaQuantifier.ForAll, "j", index, equality),
                Bind(FormulaQuantifier.Exists, "hT", Call("IsTraceClass", product),
                    And(Call("HasSum", l, target),
                        Bind(FormulaQuantifier.ForAll, "F", Call("Finset", index), tail)))));
        Formula local = Bind(FormulaQuantifier.ForAll, "j", index,
            And(Call("IsStarProjection", Call("Q", j)),
                And(Call("IsHilbertSchmidt", qr), Call("IsHilbertSchmidt", qs))));
        Formula resolution = Bind(FormulaQuantifier.ForAll, "x", h, Call("HasSum", Call("QAt", q, x), x));
        Formula hypotheses = And(local, And(resolution, Call("Summable", c)));
        return new Formula.BindMany(FormulaQuantifier.ForAll,
            [
                new(FormulaIdentifier.Create("H"), F.Id("CompleteComplexHilbertSpace")),
                new(FormulaIdentifier.Create("I"), F.Id("CountableType")),
                new(FormulaIdentifier.Create("b"), Call("HilbertBasis", h)),
                new(FormulaIdentifier.Create("R"), op),
                new(FormulaIdentifier.Create("S"), op),
                new(FormulaIdentifier.Create("Q"), Call("Family", index, op)),
                new(FormulaIdentifier.Create("c"), Call("Family", index, F.Id("Real")))
            ], new Formula.Logic(
                And(Bind(FormulaQuantifier.ForAll, "j", index,
                    new Formula.Relation(Call("c", j), FormulaRelationOperator.Equal, localBound)), hypotheses),
                FormulaLogicOperator.Implies, conclusion));
    }

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), domain, body);
    private static Formula And(Formula lhs, Formula rhs) => new Formula.Logic(lhs, FormulaLogicOperator.And, rhs);
    private static Formula Mul(Formula lhs, Formula rhs) => new Formula.Binary(lhs, FormulaBinaryOperator.Multiply, rhs);
}
