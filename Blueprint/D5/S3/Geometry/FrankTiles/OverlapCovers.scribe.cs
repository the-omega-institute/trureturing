using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FrankTiles;

internal sealed class OverlapCoversDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/FrankTiles/OverlapCovers";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/frank2026cantorval");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Covers of signed overlaps and the exact description of the tile frontier.",
        H("Exact covers and the real frontier"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("overlap-radius"),
                DeclarationHandle.Create(Module + ".overlapRadius"),
                H("Full overlap radius"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The largest absolute displacement of an actual integer overlap is floor((M+1)/2)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("forward-word-displacement"),
                DeclarationHandle.Create(Module + ".forwardWordDisplacement"),
                H("Forward word displacement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For the two length-n words d,e stored in reverse chronological order, the final forward displacement is 3^n s + wordValue(k,d)-wordValue(k,e)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("run-reverse-forward-word"),
                DeclarationHandle.Create(Module + ".run_reverse_forward_word"),
                H("Forward and reverse word accounting"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("From t=forwardWordDisplacement(k,n,s,d,e), the reverse run with input e returns exactly (s,d). The words d,e are stored in reverse chronological order and the residue rule determines every output."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("folded-forward-word-count"),
                DeclarationHandle.Create(Module + ".folded_forward_word_count"),
                H("Exact labelled forward word count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For positive core heights i,j, the number of ordered length-n word pairs ending at absolute height j from i equals the (i,j) entry of the nth power of the forward contact matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("overlap-cylinder-witness"),
                DeclarationHandle.Create(Module + ".overlap_cylinder_witness"),
                H("Every overlap point has a cylinder"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For any length n, a point in O_s is carried by a reversed digit word from an actual terminal overlap in the full integer displacement range."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("overlap-eq-signed-cylinders"),
                DeclarationHandle.Create(Module + ".overlap_eq_signed_cylinders"),
                H("Exact finite signed cylinder decomposition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For all k,n,s, take each terminal integer t between -floor((M+1)/2) and floor((M+1)/2) and each reverse word w whose run starting at t ends at s. The union of wordHomeomorph(k,w) applied to O_t equals O_s. Both the pointwise witnesses and the reverse inclusions are proved."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cylinder-diam"),
                DeclarationHandle.Create(Module + ".cylinder_diam"),
                H("Cylinder diameter at depth n"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The diameter of the affine image of the whole tile under a length-n word is the tile diameter divided by 3^n."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("volume-overlap-eq-zero"),
                DeclarationHandle.Create(Module + ".volume_overlap_eq_zero"),
                H("Every nonzero overlap is null"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let R=floor((M+1)/2) and N=2R+1. For every initial integer in the full overlap range at least one length-N word is absorbed. The range is invariant, so at length Nb at most (3^N-1)^b words survive from each state. The exact cylinder decomposition covers any nonzero overlap by at most (2R+1)(3^N-1)^b affine tile copies, each of length at most ((M+1)/2)·3^(-Nb). The total volume bound tends to zero because (3^N-1)/3^N<1. This includes all orders and singleton endpoint states."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nonzero-integer-overlaps-have-empty-interior"),
                DeclarationHandle.Create(Module + ".nonzeroIntegerOverlapsHaveEmptyInterior"),
                H("Empty interiors of nonzero overlaps"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Lebesgue-null subsets of the real line have empty interior, so the condition required by the frontier formula holds at every order."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("frontier-tile-eq-overlaps"),
                DeclarationHandle.Create(Module + ".frontier_tile_eq_overlaps"),
                H("Exact real boundary decomposition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural k the frontier of K_k is exactly the finite union of O_s over all nonzero integer displacements with nonempty overlap. Compactness, covering by integer translates, regular closedness, and the overlap nullity establish this geometric identity."))),
                DescribeRole.Theorem))));
}
