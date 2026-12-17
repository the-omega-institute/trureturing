using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information;

internal sealed class OrthogonalRecordEntropyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Information/OrthogonalRecordEntropy.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Orthogonal fragment records retain the entire classical entropy of a pointer "
            + "distribution, conditional on the supplied record structure.",
        H("Orthogonal Records and Pointer Information"),
        Blocks(
            Paragraph(Text(
                "Let p be any finite probability distribution and rho_i any fragment density "
                    + "states. The physical hypothesis is explicit: rho_i rho_j = 0 for i != j. "
                    + "No observer assumption is claimed to imply this record structure. "
                    + "Zero weights and singular density states are allowed.")),
            Result("orthogonal-mixture", "orthogonal_mixture_entropy",
                "Entropy of an orthogonal mixture",
                "For the mixture sum_i p_i rho_i, its von Neumann entropy equals H(p) plus "
                    + "sum_i p_i S(rho_i). WeightedEntropy denotes that latter finite sum. "
                    + "Orthogonal positive operators are the positive and negative parts of "
                    + "their difference. Functional calculus and the scalar product identity "
                    + "for negative x log x give the decomposition.",
                Disp(Seq(Call("Orthogonal", Rho), Sp, Rightarrow, Sp,
                    Call("S", Call("mixture", F.Id("p"), Rho)), Sp, Eq, Sp,
                    Call("H", F.Id("p")), Sp, Plus, Sp,
                    Call("WeightedEntropy", F.Id("p"), Rho)))),
            Result("cq-record-entropy", "entropy_recordState",
                "Entropy of a classical pointer with arbitrary quantum fragments",
                "For arbitrary fragment densities rho_i, the whole states |i><i| tensor "
                    + "rho_i are pairwise orthogonal because the pointer states are orthogonal. "
                    + "Thus the record entropy is H(p) plus sum_i p_i S(rho_i), without "
                    + "requiring orthogonality of the fragment states. Zero weights and "
                    + "singular fragment states are included.",
                Disp(Seq(Call("S", Call("recordState", F.Id("p"), Rho)), Sp, Eq, Sp,
                    Call("H", F.Id("p")), Sp, Plus, Sp,
                    Call("WeightedEntropy", F.Id("p"), Rho)))),
            Paragraph(Text(
                "For a low-energy projection, the two sectors are orthogonal on the "
                    + "measured system. Their side-information marginals can coincide. "
                    + "With discarded weight q and sector marginal entropies Sₗ and Sₕ, "
                    + "the largest conditional entropy error over joint states with those "
                    + "sector marginals is h(q) + q(Sₗ + Sₕ). Purifying the low sector and "
                    + "taking the high sector independent of the same side-information "
                    + "marginal gives equality. The Library entry for Tu and colleagues "
                    + "gives the analytic energy-constrained optimization and its scope.")),
            Paragraph(Text(
                "A memory of dimension r restricts the Schmidt rank in each pure "
                    + "discarded branch to r. Its maximum entropy per unit of energy is "
                    + "the Gibbs parameter at which the partition sum of the first r "
                    + "discarded levels equals one. This controls the negative signed "
                    + "conditional entropy error up to terms from the sector flag and "
                    + "the retained sector. The energy spectrum and the memory dimension "
                    + "are specified separately from the sector observation.")),
            Paragraph(Text(
                "For pure inputs, the maximum negative signed error is the Gibbs entropy "
                    + "envelope on one ground vector and the first r − 1 available discarded "
                    + "levels. If the discarded sector is nonempty and the energy budget is "
                    + "positive, a second retained eigenvector allows a rank-two input to "
                    + "exceed this maximum. With a fixed joint retained block of rank k, "
                    + "a mixed optimizer can be chosen with rank k and at most rk discarded "
                    + "system directions on the lowest discarded energies.")),
            Paragraph(Text(
                "A fixed retained block gives two spectral bounds for the negative signed "
                    + "error. Merging the discarded weight into the largest retained eigenvalue "
                    + "minimizes the input entropy. Raising the smallest memory eigenvalues "
                    + "to a common floor maximizes the memory entropy. Both bounds are attained "
                    + "exactly when the available tail energy can realize the resulting memory "
                    + "spectrum as a pure tail. With one accessible tail direction the two "
                    + "spectra are coupled by the same singular values, which give an exact "
                    + "optimization via a scalar equation.")),
            Paragraph(Text(
                "With a qubit memory and a fixed retained block, a pure discarded block "
                    + "attains the exact optimum at every feasible energy. The first "
                    + "discarded energy gap limits the smaller Schmidt weight. The "
                    + "optimizer raises that weight until the memory marginal is balanced "
                    + "or the energy budget is exhausted. Mixed discarded blocks can "
                    + "tie only when one discarded system direction is accessible and "
                    + "the retained joint and memory spectra are both uniform on two levels.")),
            Paragraph(Text(
                "For a rank-two retained block with pure qutrit memory and two discarded "
                    + "system modes, an explicit two-qubit marginal construction gives the "
                    + "sharp entropy error at every energy and discarded probability. The "
                    + "optimum comes from endpoints and roots of polynomials of degree at "
                    + "most three. At discarded weight at most two thirds, the first energy "
                    + "gap gives a closed-form transition between necessarily mixed tails "
                    + "and pure attainment. At discarded weight nine tenths, a mixed tail "
                    + "can still strictly improve on all pure tails at that transition budget.")),
            Paragraph(Text(
                "For a uniform rank-N retained block with pure memory of dimension N + 1, "
                    + "a bound s on the joint tail rank repeats each tail energy s times. "
                    + "The Gibbs entropy on the N lowest resulting energies, or all of them "
                    + "when fewer exist, is the exact first-order entropy coefficient "
                    + "after subtracting the binary mixing entropy. The first excitation "
                    + "gap then gives positive energy budgets where every optimum needs "
                    + "joint tail rank at least N. A rank-N completion attains the "
                    + "first-order optimum using only the lowest energy direction.")),
            Result("pointer-information", "orthogonal_record_trace_gives_sbs_consensus",
                "The fragment carries all pointer information",
                "The joint state is sum_i p_i |i><i| tensor rho_i. Its system marginal is "
                    + "the diagonal pointer distribution and its fragment marginal is the "
                    + "mixture. Both marginals are computed by partial trace. Applying the "
                    + "entropy decomposition to the joint state and fragment gives I = H(p). "
                    + "This equality is the information content of the conditional result; "
                    + "measurement instruments and multi-observer protocols are outside scope.",
                Disp(Seq(Call("Orthogonal", Rho), Sp, Rightarrow, Sp,
                    Call("quantumMutualInformation", Call("recordState", F.Id("p"), Rho)),
                    Sp, Eq, Sp, Call("H", F.Id("p"))))))));

    private static DocumentBlock Result(
        string id, string declaration, string title, string text, Formula statement) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Module + declaration), H(title),
            StatementSource.FromAuthor(statement), AssessedProvenance.FromLiterature(
                LibraryNoteRef.Create("D5/L/Quantum/le2019orthogonalrecords")),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);
}
