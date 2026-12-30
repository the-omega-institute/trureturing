using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Thermal;

internal sealed class ObservableLeakageOrder19CutoffDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reversal asymmetry of four-dimensional observable-algebra leakage obeys an exact order-19 finite-jet cutoff from the real traceless degree-four Cayley-Hamilton recurrence and the six-gap diagonal annihilator.",
        H("Order-19 finite-jet cutoff for four-dimensional observable-algebra leakage"),
        Blocks(
            Paragraph(Text("For the factored reversal-asymmetry product 4 Delta(t) = zeta(t) D(t), the odd off-diagonal factor zeta(t) is built from complex moments a_n satisfying a real traceless degree-four Cayley-Hamilton recurrence, while the even diagonal imbalance D(t) is governed by the six squared Bohr gaps of four real eigenvalues.")),
            Paragraph(Text("Vanishing of the odd Taylor coefficients through order 7 forces zeta(t) to vanish identically, and vanishing of the even diagonal moments through order 12 forces D(t) to vanish identically. Consequently, vanishing of the combined odd Cauchy-product jet through order 19 forces every odd coefficient to vanish identically.")),
            DefNode("zetaCoeff", "Odd off-diagonal asymmetry Taylor coefficient",
                "For a complex moment sequence a_n, zetaCoeff a m gives the coefficient of t^(2m+1) in 4 Im(E(t)* O(t))."),
            DefNode("diagGapMoment", "Even Bohr-gap diagonal imbalance moment",
                "For four real eigenvalues lam and weights p, q, diagGapMoment lam p q k is twice the weighted sum over pairs i < j of (p_i p_j - q_i q_j) (lam_i - lam_j)^(2k)."),
            DefNode("SatisfiesCH4", "Real traceless degree-four Cayley-Hamilton recurrence",
                "Predicate stating that a_0 = 0 and a_n = -e2 a_{n-2} + e3 a_{n-3} - e4 a_{n-4} for all n >= 4."),
            DefNode("leakageOddCoeff", "Odd Cauchy-product reversal-asymmetry coefficient",
                "The degree-(2N+1) odd coefficient (1/4) sum_{m=1}^{N-1} zetaCoeff a m * ((-1)^(N-m-1) / (2(N-m))!) diagGapMoment lam p q (N - m)."),
            ThmNode("zetaCoeff_all_zero_of_three_five_seven", "Order-7 off-diagonal Cayley-Hamilton cutoff",
                "If a obeys SatisfiesCH4 e2 e3 e4 a and zetaCoeff a 1 = zetaCoeff a 2 = zetaCoeff a 3 = 0, then zetaCoeff a m = 0 for every natural m."),
            ThmNode("diagGapMoment_all_zero_of_first_six", "Order-12 diagonal six-gap cutoff",
                "For any real eigenvalues lam and weights p, q on Fin 4, if diagGapMoment lam p q k = 0 for k = 1, 2, 3, 4, 5, 6, then diagGapMoment lam p q k = 0 for every k >= 1."),
            ThmNode("order19_finite_jet_cutoff", "Combined order-19 finite-jet cutoff",
                "Under SatisfiesCH4 e2 e3 e4 a, vanishing of leakageOddCoeff a lam p q N for every 1 <= N <= 9 forces leakageOddCoeff a lam p q N = 0 for all natural N."))));

    private static DocumentBlock DefNode(string name, string title, string prose) => Describe.Lean(
        DescribeId.Create("observable-leakage-ord19-" + name.Replace('_', '-').ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
        AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static DocumentBlock ThmNode(string name, string title, string prose) => Describe.Lean(
        DescribeId.Create("observable-leakage-ord19-" + name.Replace('_', '-').ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
        AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
