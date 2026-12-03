using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking;

internal sealed class TailHittingTimeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/TailHittingTime.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Estimation/breenkemptonknudsonshumway2026nonbacktracking");
    private static readonly AssessedProvenance PaperDefinition = AssessedProvenance.FromLiterature(Source);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equality of the two vertex Kemeny constants forces locally uniform return times.",
        H("Non-backtracking Kemeny equality and return times"),
        Blocks(
            Paragraph(Text("Breen, Kempton, Knudson and Shumway start the arc chain at the ordered edge (X₀,X₁). The vertex at time k is the tail of the dart (Xₖ,Xₖ₊₁). Definition 3.1 uses the expected first visit, including time zero, averaged over outgoing starting darts. Condition 3.2 uses the positive return after a specified first edge.")),
            Definition("transition", "Uniform non-backtracking transition",
                "From a dart a, a dart b has weight 1/(degree(a.snd) − 1) if b.fst = a.snd and b differs from the reverse of a. Every other transition has weight zero.", PaperDefinition),
            Definition("firstTail", "Censored first tail visit",
                "For horizon zero, the censored time is zero. At horizon n+1 it is zero if the starting tail equals the target, and otherwise one plus the censored time of the remaining horizon-n path from the next dart. This counts the first tail visit, truncated at the horizon."),
            Definition("truncatedMean", "Expected censored time",
                "Sum the censored time over all length-n futures, weighted by the product of the n transition weights."),
            Definition("hittingTime", "Expected first tail visit",
                "Take the supremum of the expected censored times over all natural horizons."),
            Definition("truncatedReturnMean", "Expected censored positive visit",
                "Sum one plus the censored time from the next dart over the length-(n+1) futures, with their product weights. On the target fibre this is the first positive return censored at n+1."),
            Definition("returnTime", "Expected positive visit",
                "Take one plus the transition-row average of hittingTime. At an outgoing dart of the target this is the mean return conditional on that first dart."),
            Definition("outside", "Complement of the target fibre",
                "This function is zero on darts with the given tail and one on all other darts."),
            Definition("dirichlet", "Dirichlet matrix",
                "Subtract the transition matrix with its target-fibre rows set to zero from the identity matrix."),
            Definition("stationary", "Uniform stationary matrix",
                "Every entry is the reciprocal of the number of darts.", PaperDefinition),
            Definition("fundamental", "Arc fundamental matrix",
                "Take the inverse of the identity minus the transition matrix plus the uniform stationary matrix.", PaperDefinition),
            Definition("tailIndicator", "Target fibre indicator",
                "This function is one on darts with the given tail and zero on all other darts."),
            Definition("vertexMass", "Stationary vertex mass",
                "Divide the vertex degree by the number of darts, which is twice the number of undirected edges.", PaperDefinition),
            Definition("vertexMeans", "Vertex first-hit means",
                "For vertices u and v, average the means of first hitting the tail fibre at v over all darts with tail u. The number of such darts is the degree of u."),
            Definition("vertexFundamental", "Vertex projection of the fundamental matrix",
                "For vertices u and v, pair the outgoing fibre indicator at u with the arc fundamental matrix applied to the outgoing fibre indicator at v. Divide by the degree of u. This is the algebraic expression D⁻¹ T Zₑ Tᵀ in Definition 3.6.", PaperDefinition),
            Definition("hittingKemeny", "Hitting-time Kemeny constant",
                "Average the vertex first-hit means over the starting and target vertices, weighting both by their stationary vertex masses.", PaperDefinition),
            Definition("traceKemeny", "Fundamental-matrix Kemeny constant",
                "Sum the diagonal entries of the vertex projection and subtract one.", PaperDefinition),
            Describe.Lean(DescribeId.Create("nbtail-dirichlet-theorem"), DeclarationHandle.Create(Prefix + "hitting_time_dirichlet"),
                H("The finite first-visit mean and the Dirichlet system"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every connected finite simple graph of minimum degree at least two, and every vertex v, the Dirichlet matrix B at v has unit determinant. At every dart, the censored expectations converge to the nonnegative hittingTime. The vector of these means satisfies B h = outside and equals B⁻¹ outside. The mean is zero on the target fibre and equals returnTime off the fibre. The censored positive-visit expectations converge to returnTime. For any real dart function x, the sum of x times (I − Q)x equals half the sum over ordered dart pairs (a,b) of Q(a,b) times (x(a) − x(b)) squared.")),
                    Paragraph(Text("The energy proof uses uniform weights and reversal to obtain both stochastic sums. A homogeneous solution vanishes on the target fibre and has zero energy. Equality of its values across allowed transitions propagates a starting dart value to some outgoing dart at the target along any underlying graph walk. The inverse solution is nonnegative by the minimum principle, bounds every finite censored expectation from above, and agrees with their limit by the first-step recurrence. The argument covers periodic dart chains and cycles."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("nbtail-fundamental-inverts"), DeclarationHandle.Create(Prefix + "fundamental_inverts"),
                H("Invertibility of the arc fundamental system"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a connected simple graph on Fin n with all degrees at least two and no isomorphism to the cycle graph on Fin n, the identity minus the dart transition plus the uniform stationary matrix has unit determinant. The arc fundamental matrix is its two-sided inverse. A homogeneous solution has zero total sum and zero energy. Some vertex has at least three neighbors, so each pair of its outgoing darts can follow the reverse of a third outgoing dart. The equality of values propagates from that outgoing fibre to all other darts along graph walks, forcing the solution to be constant and hence zero. The proof applies to periodic chains."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("nbtail-question-two"), DeclarationHandle.Create(Prefix + "question_two"),
                H("Breen et al., Question 2"),
                StatementSource.FromAuthor(Disp(QuestionTwoFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural n and every connected simple undirected graph on Fin n with decidable adjacency, degree at least two at every vertex, and no graph isomorphism to the n-cycle, equality of the hitting-time and trace Kemeny constants implies the following conclusion. For every target vertex v and every pair of darts with tail v, their conditional mean positive return times to v are equal. Connectedness includes nonemptiness. The conclusion is Condition 3.2 because each neighbor of v selects exactly one outgoing dart.")),
                    Paragraph(Text("For each target, center the conditional return times on its outgoing fibre at the reciprocal of its stationary vertex mass, and extend the resulting vector by zero. It has total sum zero. If that vector is u, the contribution of this target to the Kemeny difference equals the pairing of u with the arc fundamental matrix applied to u, multiplied by degree(v) divided by the squared dart count times (degree(v) − 1). The coefficient is positive. Reversal and the exclusion of the reverse dart give the fibre identity. The energy identity shows that each such pairing is nonnegative and can vanish only when the centered vector is zero. Thus equality of the Kemeny constants forces the return times to be constant on every outgoing fibre. The argument uses the algebraic projection in Definition 3.6 and includes periodic dart chains."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string name, string title, string prose, AssessedProvenance? provenance = null) =>
        Describe.Lean(DescribeId.Create("nbtail-" + name.ToLowerInvariant()), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula QuestionTwoFormula()
    {
        Formula n = F.Id("n"), g = F.Id("G"), v = F.Id("v"), a = F.Id("a"), b = F.Id("b");
        Formula vertices = Call("Fin", n);
        Formula darts = Call("Dart", g);
        Formula degreeBound = All("v", vertices,
            new Formula.Relation(D(2), FormulaRelationOperator.LessThanOrEqual, Call("degree", g, v)));
        Formula nonCycle = new Formula.Not(Call("Nonempty", Call("Iso", g, Call("cycleGraph", n))));
        Formula equalKemeny = Eq(Call("hittingKemeny", g), Call("traceKemeny", g));
        Formula uniformReturn = All("v", vertices, All("a", darts, All("b", darts,
            Implies(Eq(Call("fst", a), v), Implies(Eq(Call("fst", b), v),
                Eq(Call("returnTime", g, v, a), Call("returnTime", g, v, b)))))));
        Formula assumptions = Implies(Call("Connected", g),
            Implies(degreeBound, Implies(nonCycle, Implies(equalKemeny, uniformReturn))));
        return All("n", new Formula.NamedConstant(FormulaIdentifier.Create("Nat")),
            All("G", Call("SimpleGraph", vertices),
                Seq(OpenBracket, Call("DecidableRel", Call("Adj", g)), CloseBracket, Sp, assumptions)));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
}
