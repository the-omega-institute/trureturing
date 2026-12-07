using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.CosetActions;

internal sealed class AdditiveCosetFiberRigidityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/CosetActions/AdditiveCosetFiberRigidity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Distinct subgroup directions recover the labels of coset fibres under a numerical multiplier.",
        H("Numerical multiplier rigidity for labelled cosets"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("additive-coset-fibre-multiplier-rigidity"),
                DeclarationHandle.Create(Module + ".numerical_multiplier_rigidity"),
                H("The multiplier is one modulo the number of slots"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let V be any finite additive abelian group, let h and M be positive "
                        + "integers, and put L = hM. Let S be a nonempty subset of Z/LZ on which the "
                        + "concrete reduction to Z/MZ is injective. Choose pairwise distinct additive "
                        + "subgroups H_j of V, indexed by 1 <= j <= h-1, and arbitrary representatives "
                        + "a(x,j) in V for every x in Z/LZ and every index j. Define D as the union of "
                        + "(a(x,j) + H_j) times the singleton {x + jM}, for x in S and 1 <= j <= h-1. "
                        + "For every signed integer s coprime to |V|L, and all w in V and z in Z/LZ, "
                        + "the equality sD = D + (w,z) implies h divides s-1.")),
                    Paragraph(Text("Reduction of a label x+jM is the reduction of x. Thus two such "
                        + "labels agree only if their base points agree; the bounds on j then recover "
                        + "the index. Each nonempty fibre of D is consequently exactly the stated "
                        + "coset. Coprimality supplies an inverse to multiplication by s on both V "
                        + "and Z/LZ, including when s is negative.")),
                    Paragraph(Text("The whole-set equality transports the fibre at y to the fibre at "
                        + "sy-z, with the V coordinate translated by -w. If these fibres have directions "
                        + "H_j and H_k, subtracting two points and applying the inverse scalar proves "
                        + "H_j is contained in H_k. Applying the reverse fibre equivalence proves the "
                        + "opposite containment. The directions are equal, and their distinctness gives "
                        + "j = k. This argument uses neither equal subgroup orders nor a vector-space "
                        + "structure.")),
                    Paragraph(Text("For h >= 3, fix x in S and apply label recovery at j=1 and j=2. "
                        + "The resulting base points have equal reduction modulo M, so injectivity on "
                        + "S makes them equal. Subtracting the two label equations gives sM=M in Z/LZ. "
                        + "Hence hM divides (s-1)M in the integers; cancellation of the positive integer "
                        + "M gives the conclusion. For h=1 the conclusion is immediate, and for h=2 "
                        + "coprimality forces s to be odd."))),
                DescribeRole.Theorem),
            Paragraph(Text("The coset-fibre argument is the proof of Theorem 11 in A new family of abelian "
                + "difference sets disproving the multiplier conjecture, arXiv:2612.07668v1. The theorem "
                + "here isolates that argument for arbitrary finite additive abelian groups, distinct "
                + "subgroups of arbitrary orders, arbitrary coset representatives and signed scalars. "
                + "It asserts a necessary multiplier congruence; it does not assert any difference-set "
                + "parameters or a resolution of the multiplier conjecture. https://arxiv.org/abs/2612.07668")))));
}
