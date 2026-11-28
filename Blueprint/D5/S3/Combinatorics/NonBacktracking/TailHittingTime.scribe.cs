using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking;

internal sealed class TailHittingTimeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/TailHittingTime.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/breenkemptonknudsonshumway2026nonbacktracking");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Expected first tail visits for the non-backtracking walk on a finite simple graph.",
        H("The Dirichlet system for non-backtracking hitting times"),
        Blocks(
            Paragraph(Text("Breen, Kempton, Knudson and Shumway start the arc chain at the ordered edge (X₀,X₁). The vertex at time k is the tail of the dart (Xₖ,Xₖ₊₁). Definition 3.1 uses the expected first visit, including time zero, averaged over outgoing starting darts. Condition 3.2 uses the positive return after a specified first edge.")),
            Definition("transition", "Uniform non-backtracking transition",
                "From a dart a, a dart b has weight 1/(degree(a.snd) − 1) if b.fst = a.snd and b differs from the reverse of a. Every other transition has weight zero."),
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
                "Every entry is the reciprocal of the number of darts."),
            Definition("fundamental", "Arc fundamental matrix",
                "Take the inverse of the identity minus the transition matrix plus the uniform stationary matrix."),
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
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create("nbtail-" + name.ToLowerInvariant()), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
