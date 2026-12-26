using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class FiniteCoverLocalityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite owner-incidence covers and sparse residual locality.",
        H("Finite owner-incidence covers and sparse residual locality"), Blocks(
            Describe.Lean(DescribeId.Create("finite-cover-incidence-square"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality.incidence_weighted_square"),
                H("Occurrence-weighted square sum equals the edge-degree weighted square sum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The identity counts every occurrence, even when a tetrahedron has repeated edge owners. The sum over local occurrences therefore has the exact owner-degree weights."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-cover-fibre-equivalence"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality.fibreEquiv"),
                H("Sheet permutations induce an explicit equivalence of owner stars"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A separate permutation may be assigned to each occurrence when constructing the lifted owner incidence. Projection to the base occurrence on a fixed lifted owner fibre is an equivalence, whose inverse uses the inverse sheet permutation. The incidence construction is not a theorem that arbitrary permutations glue tetrahedral faces compatibly."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-cover-cone-star-lift"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality.cone_star_lift"),
                H("The base occurrence angles have exactly the same sum in every lifted owner star"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Pulling the occurrence-angle function back from the base leaves every lifted owner sum unchanged by the fibre equivalence. In particular, a supplied base sum of two pi is preserved. Genuine geometric realizability of the complete lift requires additional compatible face gluing."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-cover-residual-locality"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality.residual_locality_bound"),
                H("Sparse contractive residuals have exponentially localized response"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a supplied finite residual equation x equals b plus Kx, assume K vanishes outside the given adjacency relation, every absolute row sum is at most q in [0,1), and the forcing magnitude is bounded by B and vanishes off the source. At an owner whose first n backward propagation layers miss the source, the magnitude is at most q to the n times B divided by one minus q. The absolute row-sum condition is a hypothesis, not a numerical certificate for the hyperideal carrier or an unconditional co-volume Hessian statement."))), DescribeRole.Theorem))));
}
