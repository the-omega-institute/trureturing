using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Semigroups;

internal sealed class WuRelativeEnergyBregmanDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.";
    private static readonly LibraryNoteRef Wu = LibraryNoteRef.Create("D5/L/SpinModels/wu2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A pointwise comparison for the two normalized resolvents of the Wu energy.",
        H("Normalized-resolvent energy remainder"),
        Blocks(
            Entry("hs-norm", "hsNorm", "Hilbert–Schmidt norm",
                "The norm of a finite complex square matrix is its Frobenius norm.",
                DescribeRole.Definition),
            Entry("trace-re", "traceRe", "Real trace",
                "The real part of the ordinary complex matrix trace.", DescribeRole.Definition),
            Entry("resolvent", "resolvent", "Relative resolvent",
                "The normalized resolvent of S is R(S)=(I+S)⁻¹.",
                DescribeRole.Definition),
            Entry("first-variation", "firstVariation", "First variation",
                "For finite complex matrices S,T,B,C the linear term is "
                + "2 Re Tr(BᴴC)−Re Tr(BᴴSB)−Re Tr(BᴴBT).",
                DescribeRole.Definition),
            Entry("remainder", "remainder", "Energy remainder",
                "Subtract the reference Re Tr(BᴴB) and the first variation from "
                + "Re Tr((B+C)ᴴR(S)(B+C)R(T)).", DescribeRole.Definition),
            Entry("derivative", "hasDerivAt_energy_zero", "Actual directional derivative",
                "For arbitrary finite complex S,T,B,C, simultaneously scale S,T,C by a "
                + "real parameter t. The real trace Re Tr((B+tC)ᴴR(tS)(B+tC)R(tT)) "
                + "has derivative at zero equal to the first variation.",
                DescribeRole.Theorem),
            Entry("pointwise-lower", "remainder_lower", "Pointwise remainder lower bound",
                "Let S and T be Hermitian matrices of operator norm at most d, "
                + "with 0 ≤ d ≤ 1/4. B and C are arbitrary complex square matrices "
                + "on the same finite index set. The remainder is at least "
                + "(1+d)⁻²‖C‖²_HS−4‖B‖_op‖C‖_HS(‖S‖_HS+‖T‖_HS)"
                + "−‖B‖²_op(‖S‖²_HS+‖T‖²_HS). Both inverse translates are positive. "
                + "The proof expands the exact trace remainder using R(S)−I+S=S²R(S) "
                + "and its counterpart for T. It lower bounds the pure C term using the "
                + "resolvent floors, keeps both positive second-order pure B terms, and "
                + "bounds the remaining mixed traces by Hilbert–Schmidt Cauchy–Schwarz. "
                + "In the normalization of companion theory §26, P=(cM₀+uI)⁻¹, Q=(M₀+uI)⁻¹, F(M)=JM−cMJ, S=cP^(1/2)YP^(1/2), T=Q^(1/2)YQ^(1/2), B=P^(1/2)F(M₀)Q^(1/2), and C=P^(1/2)F(Y)Q^(1/2). "
                + "Physical substitution and integration are separate obligations.",
                DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose,
        DescribeRole role) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Wu),
            Blocks(Paragraph(Text(prose))), role);
}
