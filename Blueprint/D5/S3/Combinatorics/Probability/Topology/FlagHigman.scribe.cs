using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.Topology;
internal sealed class FlagHigmanDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Probability/Topology/FlagHigman.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "FlagHigman", H("Higman relation witnesses and marked curvature obstruction on literal flag paths"), Blocks(
            Paragraph(Text("The actual rank-colored incidence carrier, curved scalar face data, and projective path gain are inherited from CurvedFlagHolonomy and ProjectiveFlagPaths. We use the classical Higman least-prime proof (G. Higman, A Finitely Generated Infinite Simple Group, JLMS 26 (1951), DOI 10.1112/jlms/s1-26.1.61) to eliminate finite-order projective images. Native new content also records the actual triangular chain of path moves, proves the scalar matrix-valued discrepancy and exact integer boundary, and proves a marked commutator phase obstruction. The four relation contractions and commutator contraction are explicit proof data on the literal flag carrier; this module does not construct the particular full aspherical presentation complex or prove finite order of every complex unitary projective image. Finite-field image order is discharged without an extra premise. No approximation or historical-priority claim.")),
            Describe.Lean(DescribeId.Create("all-finite-order-trivial"), DeclarationHandle.Create(Prefix + "all_finite_order_trivial"),
                H("all finite order trivial"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The least prime dividing the order of a nontrivial gain descends to a smaller prime in its predecessor; each gain in a squaring-conjugation family of individually finite order is therefore the identity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("higman-witness"), DeclarationHandle.Create(Prefix + "HigmanWitness"),
                H("HigmanWitness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Four actual based flag loops with explicit literal triangle-move proofs of all four Higman squaring relations."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marked-gains-trivial"), DeclarationHandle.Create(Prefix + "marked_gains_trivial"),
                H("marked gains trivial"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every marked projective loop in such a witness has gain one when its projective images have finite order."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-field-marked-gains-trivial"), DeclarationHandle.Create(Prefix + "finite_field_marked_gains_trivial"),
                H("finite field marked gains trivial"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite matrix field, finite order in the genuine quotient of matrix units is automatic."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raw-path-gain"), DeclarationHandle.Create(Prefix + "rawPathGain"),
                H("rawPathGain"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Ordered product of actual matrix units along the signed literal flag path, before passing to the scalar quotient."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("integral-move"), DeclarationHandle.Create(Prefix + "IntegralMove"),
                H("IntegralMove"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual triangle and backtrack move relation enriched by its accumulated oriented integer two-chain; each triangle move contributes its own unit triangular cell, inversions negate and compositions add."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("integral-move-gain"), DeclarationHandle.Create(Prefix + "integral_move_gain"),
                H("integral move gain"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every such move has exact full matrix transport discrepancy equal to the scalar evaluation of its recorded actual triangle chain."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("commutator-path"), DeclarationHandle.Create(Prefix + "commutatorPath"),
                H("commutatorPath"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal based path p q p inverse q inverse."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("higman-torus-phase"), DeclarationHandle.Create(Prefix + "higman_torus_phase"),
                H("higman torus phase"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two Higman witnesses at a shared literal vertex with finite-order projective images force scalar raw gains for the two marked loops; the recorded chain of any triangular contraction of their commutator has phase evaluation one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-field-higman-torus-obstruction"), DeclarationHandle.Create(Prefix + "finite_field_higman_torus_obstruction"),
                H("finite field higman torus obstruction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A nontrivial prescribed phase on the actual marked commutator contraction excludes all positive finite matrix widths over a finite field, without a separate finite-order premise."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("path-inc"), DeclarationHandle.Create(Prefix + "pathInc"),
                H("pathInc"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Signed count of traversals of an actual rank-colored edge in a literal path."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("integral-move-boundary"), DeclarationHandle.Create(Prefix + "integral_move_boundary"),
                H("integral move boundary"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual signed edge boundary of the recorded integer triangle chain equals the difference of the two physical path counts."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("torus-chain-closed"), DeclarationHandle.Create(Prefix + "torus_chain_closed"),
                H("torus chain closed"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A recorded commutator contraction automatically gives an edge-balanced integer triangular chain, since the commutator has zero signed traversal count."))), DescribeRole.Theorem)
        )));
}
