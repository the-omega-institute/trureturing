using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class CartesianEdgeChartResidualDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact Cartesian axial chart and cap slab",
        H("Exact Cartesian axial chart and cap slab"), Blocks(
            Describe.Lean(DescribeId.Create("cartesian-velocity-metric"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_velocity_pairing"),
                H("The true tangent metric in Cartesian coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The original physical parameterization has this exact Lorentz velocity pairing."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cartesian-unit-volume"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_gram_det_one"),
                H("Native metric determinant equals one"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The axial and normal tangent columns are orthogonal in the indicated entries, with unit Gram determinant including at the axis."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cartesian-polar-pair"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_polar_pairing"),
                H("Exact polar cut pairing"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual chart and its axial polar vector give the stated hyperbolic sine factor."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cartesian-sheet-inverse"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_sheet_inverse"),
                H("The future sheet has an explicit Cartesian inverse"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal chart recovers each future unit Lorentz point from the logarithmic axial coordinate and its two normal coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cartesian-axis-readout"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.actual_axis_readout"),
                H("Exact inverse axial readout"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Reading the logarithmic axial coordinate recovers the original coordinate at every normal radius."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cartesian-global-chart"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.futureSheetEquiv"),
                H("A global bijective Cartesian chart"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual parameterization is equivalent to the full future sheet, by the two inverse identities. This is a set equivalence, not yet a global manifold topology theorem."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cartesian-cap-slab"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.cap_slab_pullback"),
                H("The two cap cuts select exactly an axial slab"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Both oriented polar inequalities pull back to the stated pair of axial inequalities, independently of the normal coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cartesian-global-slab"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.axialSlabEquiv"),
                H("Global Cartesian equivalence of the closed physical slab"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The full future-sheet equivalence restricts to the exact cut region, with unrestricted normal coordinates and the axis included."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cartesian-slab-rotation"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.physicalSlabRotation"),
                H("Physical slab rotation as a genuine bijection"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A normal-plane rotation of unit cosine-sine coordinates transports through the chart to a bijection of the physical slab."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cartesian-slab-rotation-formula"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual.physicalSlabRotation_formula"),
                H("The transported rotation is the actual ambient normal-plane operation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On every point of the physical slab the transported bijection fixes time and axial components and rotates exactly the literal two normal coordinates."))), DescribeRole.Theorem))));
}
