using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class SharedNullHolonomyClockDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two opposite null spin shears give an exact obstruction to returning a shared positive clock.",
        H("A shared spin clock for two null holonomies"),
        Blocks(
            Paragraph(Text("Thurston's Geometry and Topology of Three-Manifolds, Section 5.4, gives the adapted fixed points for parabolic isometries. The clock return calculation uses upper and lower unipotent spin matrices in the basis of the two fixed lines.")),
            Describe.Lean(
                DescribeId.Create("shared-null-holonomy-clock-pencil"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/SharedNullHolonomyClock.null_shear_clock_pencil"),
                H("The relative clock pencil under either null shear"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any complex shear amplitude and Hermitian two by two clock with real diagonal entries, the determinant of the carried clock minus the pencil parameter times the initial clock is D(t²−2t+1)−|z|²c²t. Here D is the clock determinant and c is its upper or lower diagonal entry for an upper or lower shear respectively. This polynomial identity includes clocks with zero determinant."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shared-null-holonomy-clock-minimum"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/SharedNullHolonomyClock.shared_clock_minimum"),
                H("Sharp shared-clock trace excess with a unique positive ray"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take nonzero complex amplitudes a and b and a Hermitian clock with positive diagonal entries u and v and positive determinant D. Evaluate the two carried-clock pencils at unit argument and divide their negated real parts by D. In the basis of the fixed spinor lines the larger readout is at least |a||b|. Equality holds exactly when the off-diagonal clock entry vanishes and |a|u=|b|v. In particular u=|b| and v=|a| give a positive attaining clock."))),
                DescribeRole.Theorem)
        ), []));
}
