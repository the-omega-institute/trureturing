using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum;

internal sealed class ChannelFixedStateDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Watrous =
        LibraryNoteRef.Create("D5/L/Quantum/watrous2018theory");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create("Positive trace-preserving finite-dimensional matrix maps admit invariant states.", H("Invariant States of Finite-Dimensional Channels"), Blocks(
            Paragraph(Text("For a channel with GNS or KMS detailed balance, sector projections "
                + "commuting with its faithful stationary state preserve detailed balance of the "
                + "retained dynamics and the sector return channels. The resulting hybrid coupling "
                + "matrix is reversible. A three-level example shows that repeated observation "
                + "in a noncommuting basis can yield a nonreversible coupling.")),
            Describe.Lean(DescribeId.Create("positive-trace-preserving-matrix-maps-admit-invariant-states"), DeclarationHandle.Create("D5/S3/Quantum/ChannelFixedState.channel_fixed_state_exists"), H("Positive trace-preserving matrix maps admit invariant states"), StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("n"), Esc,
                    OpenBracket,
                    Operatorname, Grp(F.Id("Fintype")), Open, F.Id("n"), Close,
                    CloseBracket, Sp,
                    OpenBracket,
                    Operatorname, Grp(F.Id("Nonempty")), Open, F.Id("n"), Close,
                    CloseBracket, Comma, Esc,
                    Forall, Sp, Phi, Colon, Sp,
                    Operatorname, Grp(F.Id("LinearMap")),
                    Underscore, Grp(Mathbb, Grp(F.Id("C"))),
                    Open,
                    F.Id("M"), Underscore, Grp(F.Id("n")), Open, Mathbb, Grp(F.Id("C")), Close,
                    Comma, Sp,
                    F.Id("M"), Underscore, Grp(F.Id("n")), Open, Mathbb, Grp(F.Id("C")), Close,
                    Close,
                    Comma, Esc,
                    Open, Forall, Sp, Rho, Comma, Esc,
                    Operatorname, Grp(F.Id("PosSemidef")), Open, Rho, Close,
                    Sp, Rightarrow, Sp,
                    Operatorname, Grp(F.Id("PosSemidef")), Open, Phi, Open, Rho, Close, Close,
                    Close, Sp, Land, Sp,
                    Open, Forall, Sp, Rho, Comma, Esc,
                    Operatorname, Grp(F.Id("tr")), Open, Phi, Open, Rho, Close, Close,
                    Eq, Operatorname, Grp(F.Id("tr")), Open, Rho, Close,
                    Close, Sp, Rightarrow, Sp,
                    Exists, Sp, Rho, Comma, Esc,
                    Operatorname, Grp(F.Id("PosSemidef")), Open, Rho, Close,
                    Sp, Land, Sp,
                    Operatorname, Grp(F.Id("tr")), Open, Rho, Close, Eq, D(1),
                    Sp, Land, Sp, Phi, Open, Rho, Close, Eq, Rho))), AssessedProvenance.FromLiterature(Watrous), Blocks(Paragraph(Text(
                    "Let n be a nonempty finite index type. Every complex-linear endomorphism of the n-by-n complex matrices that preserves positive semidefiniteness and trace has a positive semidefinite trace-one fixed point. Complete positivity is not assumed. The proof starts from the normalized identity and forms the Cesaro averages of its forward orbit. Positivity and trace preservation keep every average in the state space; nonnegative eigenvalues summing to one bound the operator norm, so finite-dimensional compactness supplies a convergent subsequence. The difference between an average and its image is a telescoping endpoint term divided by the averaging length and therefore tends to zero, forcing the subsequential limit to be fixed. This is a linear-algebraic compactness proof and does not invoke Brouwer's fixed-point theorem. Watrous, The Theory of Quantum Information (2018), Section 4.4, supplies the literature anchor for the standard finite-dimensional channel fixed-point setting. This theorem is only the invariant-state existence base: the pure-fixed-point premise of Theorem 4.5, complete positivity, the tangent factor, and equivalence with an interior faithful invariant state remain separate open obligations."))), DescribeRole.Theorem))));
}
